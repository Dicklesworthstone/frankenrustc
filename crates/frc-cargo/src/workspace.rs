//! Which manifests have a say in a build: that of the workspace, those of its members, and those of all packages that one
//! of them names with a path.
//!
//! The rules follow `src/workspace/workspace.rs` and `src/util/workspace.rs` of Cargo at commit
//! 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d (MIT or Apache-2.0).

use crate::facts::Files;
use crate::manifest::{Package, is_excluded, normal, root_of};
use crate::value::{Table, Value};
use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};

/// The folder of the workspace for which Cargo works in a folder. `manifest` is what `--manifest-path` says, and `home` is
/// Cargo's own folder.
pub fn find(files: &mut Files, folder: &Path, manifest: Option<&str>, home: &Path) -> Result<PathBuf, String> {
    let path = match manifest {
        Some(path) => normal(&folder.join(path)),
        None => {
            let mut above = folder.ancestors().map(|folder| folder.join("Cargo.toml"));
            above.find(|path| files.is_there(path)).ok_or("there is no `Cargo.toml` here")?
        }
    };
    let own = path.parent().ok_or("the manifest is in no folder")?.to_owned();
    Ok(root_of(files, &path, home)?.map_or(own, |(_, root)| root))
}

/// Looks at everything in the packages of the user that Cargo looks at, so that `files` knows when it changes. `others` are
/// folders that are known already, for example from the unit graph.
pub fn look(files: &mut Files, root: &Path, others: Vec<PathBuf>, home: &Path) -> Result<(), String> {
    let mut open = others;
    open.push(root.to_owned());
    if let Some(manifest) = files.toml(&root.join("Cargo.toml"))?
        && let Some(workspace) = manifest.at(&["workspace"])
    {
        let mut found = Vec::new();
        for pattern in workspace.at(&["members"]).and_then(Value::texts).unwrap_or_default() {
            members(files, root, &pattern, &mut found)?;
        }
        open.extend(found.into_iter().filter(|folder| !is_excluded(workspace, root, folder)));
    }
    let mut seen = BTreeSet::new();
    while let Some(folder) = open.pop() {
        if !seen.insert(folder.clone()) {
            continue;
        }
        let Some(manifest) = files.toml(&folder.join("Cargo.toml"))? else { continue };
        let tables = manifest.at(&["target"]).and_then(Value::table).into_iter().flat_map(Table::values);
        for table in tables.chain([&*manifest]).chain(manifest.at(&["workspace"])) {
            let kinds =
                ["dependencies", "dev-dependencies", "dev_dependencies", "build-dependencies", "build_dependencies"];
            kinds.iter().filter_map(|kind| table.at(&[kind])).for_each(|list| add_paths(list, &folder, &mut open));
        }
        let patches = manifest.at(&["patch"]).and_then(Value::table).into_iter().flat_map(Table::values);
        patches.chain(manifest.at(&["replace"])).for_each(|list| add_paths(list, &folder, &mut open));
        if let Some(name) = manifest.at(&["package", "name"]).and_then(Value::text) {
            files.is_file(&folder.join("build.rs"));
            // Only for what it looks at.
            Package::read_in(files, &folder, name, "0.0.0", true, home)?;
        }
    }
    Ok(())
}

/// The folders of the packages in a table of dependencies.
fn add_paths(dependencies: &Value, folder: &Path, open: &mut Vec<PathBuf>) {
    let dependencies = dependencies.table().into_iter().flat_map(Table::values);
    open.extend(dependencies.filter_map(|one| Some(normal(&folder.join(one.at(&["path"])?.text()?)))));
}

/// The folders that an entry of `workspace.members` means.
fn members(files: &mut Files, root: &Path, pattern: &str, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut folders = vec![root.to_owned()];
    for part in Path::new(pattern).components() {
        let text = part.as_os_str().to_str().unwrap_or_default();
        if text.contains(['[', ']']) || text.contains("**") {
            return Err(format!("`{pattern}` in `workspace.members` is not supported"));
        }
        folders = if matches!(part, Component::Normal(_)) && text.contains(['*', '?']) {
            let mut next = Vec::new();
            for folder in folders {
                let names = files.folders(&folder);
                next.extend(names.iter().filter(|name| fits(text, name)).map(|name| folder.join(name)));
            }
            next
        } else {
            folders.iter().map(|folder| folder.join(text)).collect()
        };
    }
    found.extend(folders.iter().map(|folder| normal(folder)));
    Ok(())
}

/// Whether a name fits a pattern, in which `*` stands for any characters and `?` for one.
fn fits(pattern: &str, name: &str) -> bool {
    let mut pattern = pattern.chars();
    match pattern.next() {
        None => name.is_empty(),
        Some('*') => {
            let starts = name.char_indices().map(|(at, _)| at).chain([name.len()]);
            starts.into_iter().any(|at| fits(pattern.as_str(), &name[at..]))
        }
        Some(wanted) => {
            let mut name = name.chars();
            name.next().is_some_and(|own| wanted == '?' || own == wanted) && fits(pattern.as_str(), name.as_str())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patterns_fit_what_they_should() {
        for (pattern, name, is_fit) in [
            ("*", "abc", true),
            ("*", "", true),
            ("a*c", "abbc", true),
            ("a*c", "abcd", false),
            ("a?c", "aéc", true),
            ("a?c", "ac", false),
            ("frc-*-x*", "frc-a-b-xy", true),
            ("frc-*", "frc", false),
            ("abc", "abc", true),
            ("abc", "ab", false),
            ("é*", "éa", true),
        ] {
            assert_eq!(fits(pattern, name), is_fit, "{pattern} and {name}");
        }
    }
}
