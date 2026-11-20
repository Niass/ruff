use crate::files::IndexedFile;
use crate::glob::FileMatch;
use crate::metadata::settings::SrcSettings;
use crate::script::script_tag;
use crate::{Db, GlobFilterCheckMode, IncludeResult, Project};
use ruff_db::diagnostic::{Diagnostic, DiagnosticId, Severity};
use ruff_db::files::system_path_to_file;
use ruff_db::system::walk_directory::{
    self, DirectoryEntry, ErrorKind, WalkDirectoryBuilder, WalkState,
};
use ruff_db::system::{SystemPath, SystemPathBuf, deduplicate_nested_paths};
use std::collections::BTreeSet;
use std::panic::AssertUnwindSafe;
use std::path::PathBuf;
use std::sync::OnceLock;
use thiserror::Error;

/// Filter that decides which files are included in the project.
///
/// This struct mainly exists because `dyn Db` isn't `Send` or `Sync`, making it impossible
/// to access fields from within the walker.
#[derive(Debug)]
pub(crate) struct ProjectFilesFilter<'a> {
    /// The same as [`Project::included_paths_or_root`].
    included_paths: &'a [SystemPathBuf],

    src: &'a SrcSettings,
    force_exclude: bool,
}

impl<'a> ProjectFilesFilter<'a> {
    pub(crate) fn from_project(db: &'a dyn Db, project: Project) -> Self {
        Self {
            included_paths: project.included_paths_or_root(db),
            src: project.settings(db).src(),
            force_exclude: project.force_exclude(db),
        }
    }

    fn should_apply_filters(&self, is_explicit: bool) -> bool {
        !is_explicit || self.force_exclude
    }

    pub(crate) fn excludes_scripts(&self, is_explicit: bool) -> bool {
        self.src.exclude_scripts && self.should_apply_filters(is_explicit)
    }

    fn match_included_paths(
        &self,
        path: &SystemPath,
        mode: GlobFilterCheckMode,
    ) -> Option<CheckPathMatch> {
        match mode {
            GlobFilterCheckMode::TopDown => Some(CheckPathMatch::Partial),
            GlobFilterCheckMode::WalkRoot => Some(CheckPathMatch::Full),
            GlobFilterCheckMode::Adhoc => self
                .included_paths
                .iter()
                .filter_map(|included_path| {
                    if let Ok(relative_path) = path.strip_prefix(included_path) {
                        if relative_path.as_str().is_empty() {
                            Some(CheckPathMatch::Full)
                        } else {
                            Some(CheckPathMatch::Partial)
                        }
                    } else {
                        None
                    }
                })
                .max(),
        }
    }

    /// Matches `path` against the paths passed to `ty check` (the project root by default).
    ///
    /// Files under a check path must match `src.include` and pass `src.exclude`.
    /// An exact match on a check path sets `is_explicit`. The globs apply to
    /// explicit files only with `--force-exclude`.
    ///
    /// Callers check ignore files, source types, and script metadata separately when indexing.
    pub(crate) fn match_file(&self, path: &SystemPath, mode: GlobFilterCheckMode) -> FileMatch {
        let path_match = self.match_included_paths(path, mode);
        let is_explicit = path_match == Some(CheckPathMatch::Full);
        let inclusion = match path_match {
            None => IncludeResult::NotIncluded,
            Some(_) if self.should_apply_filters(is_explicit) => {
                self.src.files.is_file_included(path, mode)
            }
            Some(_) => IncludeResult::Included {
                literal_match: Some(true),
            },
        };
        FileMatch {
            inclusion,
            is_explicit,
        }
    }

    pub(crate) fn is_directory_included(
        &self,
        path: &SystemPath,
        mode: GlobFilterCheckMode,
    ) -> IncludeResult {
        match self.match_included_paths(path, mode) {
            None => IncludeResult::NotIncluded,
            Some(path_match) if self.should_apply_filters(path_match == CheckPathMatch::Full) => {
                self.src.files.is_directory_maybe_included(path, mode)
            }
            Some(_) => IncludeResult::Included {
                literal_match: Some(true),
            },
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CheckPathMatch {
    /// The path is a descendant of a check path.
    Partial,

    /// The path matches a check path exactly.
    Full,
}

pub(crate) struct ProjectFilesWalker {
    /// If set, the walker only visits paths that lead to one of these paths.
    ///
    /// Otherwise, the visitor walks all paths recursively, except paths that are excluded or
    /// not included by the project.
    incremental_paths: Option<BTreeSet<SystemPathBuf>>,
}

impl ProjectFilesWalker {
    pub(crate) fn full() -> Self {
        Self {
            incremental_paths: None,
        }
    }

    /// Creates a walker for indexing newly added project files incrementally.
    pub(crate) fn incremental(paths: impl IntoIterator<Item = SystemPathBuf>) -> Self {
        Self {
            incremental_paths: Some(deduplicate_nested_paths(paths).collect()),
        }
    }

    /// Walks the project paths and collects the paths of all files that
    /// are included in the project.
    ///
    /// The file-walk callback uses a cloned database. Salsa queries called inside it do not
    /// record dependencies for the query that started the walk.
    ///
    /// [`Project::files`] instead depends on the project's `file_set` input, which
    /// [`crate::ProjectDatabase::apply_changes`] updates when file or script membership changes.
    /// Queries that read the collected files' contents record those dependencies themselves.
    pub(crate) fn collect_vec(self, db: &dyn Db) -> (Vec<IndexedFile>, Vec<Diagnostic>) {
        let project = db.project();
        let root_paths = project.included_paths_or_root(db);

        let walker = if let Some(incremental_paths) = &self.incremental_paths {
            if incremental_paths.is_empty() {
                return (Vec::new(), Vec::new());
            }

            create_walker_builder(
                db,
                root_paths.iter().filter(|root| {
                    should_visit_incremental_path(root.as_path(), incremental_paths)
                }),
            )
        } else {
            create_walker_builder(db, root_paths)
        };

        let Some(walker) = walker else {
            return (Vec::new(), Vec::new());
        };

        let filter = ProjectFilesFilter::from_project(db, project);
        let files = std::sync::Mutex::new(Vec::new());
        let diagnostics = std::sync::Mutex::new(Vec::new());
        let cancellation = OnceLock::new();

        walker.run(|| {
            let db = Db::dyn_clone(db);
            let filter = &filter;
            let incremental_paths = &self.incremental_paths;
            let files = &files;
            let diagnostics = &diagnostics;
            let cancellation = &cancellation;

            // The memory walker runs on the caller's thread, where a different database may
            // already be attached. The caller tracks the file-set input, not this visitor's reads.
            let visit = move |entry: Result<DirectoryEntry, walk_directory::Error>| {
                salsa::attach_allow_change(&*db, || {
                    db.unwind_if_revision_cancelled();

                    match entry {
                        Ok(entry) => {
                            let path = entry.path();
                            if incremental_paths.as_ref().is_some_and(|incremental_paths| {
                                !should_visit_incremental_path(path, incremental_paths)
                            }) {
                                return WalkState::Skip;
                            }

                            let match_mode = if entry.depth() == 0 {
                                GlobFilterCheckMode::WalkRoot
                            } else {
                                GlobFilterCheckMode::TopDown
                            };

                            if entry.file_type().is_directory() {
                                return match filter.is_directory_included(path, match_mode) {
                                    IncludeResult::Included { .. } => WalkState::Continue,
                                    IncludeResult::Excluded => {
                                        tracing::debug!(
                                            "Skipping directory '{path}' because it is excluded by \
                                            a default or `src.exclude` pattern"
                                        );
                                        WalkState::Skip
                                    }
                                    IncludeResult::NotIncluded => {
                                        tracing::debug!(
                                            "Skipping directory `{path}` because it doesn't match \
                                            any `src.include` pattern or path specified on the CLI"
                                        );
                                        WalkState::Skip
                                    }
                                };
                            }

                            let matched = filter.match_file(path, match_mode);
                            if !matched.should_index_file(db.system(), path) {
                                match matched.inclusion {
                                    // The path matched, but the file type is unsupported.
                                    IncludeResult::Included { .. } => {}
                                    IncludeResult::Excluded => tracing::debug!(
                                        "Ignoring file `{path}` because it is excluded by \
                                        a default or `src.exclude` pattern."
                                    ),
                                    IncludeResult::NotIncluded => tracing::debug!(
                                        "Ignoring file `{path}` because it doesn't match any \
                                        `src.include` pattern or path specified on the CLI."
                                    ),
                                }
                                return WalkState::Skip;
                            }

                            // The file may have been deleted since the walker found it.
                            if let Ok(file) = system_path_to_file(&*db, path) {
                                let is_script = script_tag(&*db, file).is_some();
                                if is_script && filter.excludes_scripts(matched.is_explicit) {
                                    tracing::debug!(
                                        "Ignoring PEP 723 script `{path}` \
                                        because `exclude-scripts` is enabled."
                                    );
                                    return WalkState::Skip;
                                }

                                files.lock().unwrap().push(IndexedFile { file, is_script });
                            }
                        }
                        Err(error) => {
                            let error = match error.kind() {
                                ErrorKind::Loop { .. } => {
                                    unreachable!(
                                        "Loops shouldn't be possible without following symlinks."
                                    )
                                }
                                ErrorKind::Io { path, err } => {
                                    if let Some(path) = path {
                                        WalkError::IOPathError {
                                            path: path.clone(),
                                            error: err.to_string(),
                                        }
                                    } else {
                                        WalkError::IOError {
                                            error: err.to_string(),
                                        }
                                    }
                                }
                                ErrorKind::NonUtf8Path { path } => {
                                    WalkError::NonUtf8Path { path: path.clone() }
                                }
                            };

                            diagnostics.lock().unwrap().push(error.to_diagnostic());
                        }
                    }

                    WalkState::Continue
                })
            };
            // The OS walker joins its workers with unwrap(), losing the Salsa cancellation
            // payload if it unwinds across a worker thread. Propagate it on the caller instead.
            Box::new(move |entry| {
                match salsa::Cancelled::catch(AssertUnwindSafe(|| visit(entry))) {
                    Ok(state) => state,
                    Err(reason) => {
                        let _ = cancellation.set(reason);
                        WalkState::Quit
                    }
                }
            })
        });

        if let Some(reason) = cancellation.into_inner() {
            std::panic::resume_unwind(Box::new(reason));
        }
        (
            files.into_inner().unwrap(),
            diagnostics.into_inner().unwrap(),
        )
    }
}

pub(crate) fn create_walker_builder<I, T>(db: &dyn Db, paths: I) -> Option<WalkDirectoryBuilder>
where
    I: IntoIterator<Item = T>,
    T: AsRef<SystemPath>,
{
    let mut paths = paths.into_iter();

    let mut builder = db
        .system()
        .walk_directory(paths.next()?.as_ref())
        .standard_filters(db.project().settings(db).src().respect_ignore_files)
        .ignore_hidden(false);

    for path in paths {
        builder = builder.add(path);
    }

    Some(builder)
}

fn should_visit_incremental_path(
    path: &SystemPath,
    incremental_paths: &BTreeSet<SystemPathBuf>,
) -> bool {
    let incremental_path_is_ancestor = incremental_paths
        .range(..=path.to_path_buf())
        .next_back()
        .is_some_and(|incremental_path| path.starts_with(incremental_path));
    let incremental_path_is_descendant = incremental_paths
        .range(path.to_path_buf()..)
        .next()
        .is_some_and(|incremental_path| incremental_path.starts_with(path));

    incremental_path_is_ancestor || incremental_path_is_descendant
}

#[derive(Error, Debug, Clone, get_size2::GetSize)]
enum WalkError {
    #[error("`{path}`: {error}")]
    IOPathError { path: SystemPathBuf, error: String },

    #[error("Failed to walk project directory: {error}")]
    IOError { error: String },

    #[error("`{path}` is not a valid UTF-8 path")]
    NonUtf8Path { path: PathBuf },
}
impl WalkError {
    fn to_diagnostic(&self) -> Diagnostic {
        Diagnostic::new(DiagnosticId::Io, Severity::Error, self)
    }
}
