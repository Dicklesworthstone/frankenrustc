#!/usr/bin/env python3
"""Compares the workspace with the registries (plan section 25). Prints file:line for each violation, and exits with 1 if there is one.

usage: registry_check.py [root of the workspace]

The rules are those that neither the compiler nor clippy can check:

  lints    A crate forbids unsafe code, or it is a boundary crate with a row in registries/unsafe.toml. Then it has to explain every
           unsafe block, and clippy sees to that.
  deps     A crate from outside the workspace has a row in registries/deps.toml with a reason and an exit. A row for tests only
           does not cover shipped code. What these crates need in turn is in the list `indirect` there, so that nothing new comes in unseen.
  never    Tokio is not in the graph, not even below another crate.
  pin      Everything that names a dated nightly names the one in rust-toolchain.toml, and Igor expects the rustc of that nightly.
  stale    Every row belongs to something that exists.
"""
import os
import re
import sys
import tomllib

NEVER = re.compile(r"tokio(-.+)?")
# Records of what was, which keep their dates.
HISTORY = {"CHANGELOG.md", "COMPREHENSIVE_PLAN_FOR_FRANKENRUSTC.md", "corpora.toml", "registry_check.py", "test_registry_check.py"}


class Tree:
    def __init__(self, root):
        self.root = root
        self.found = []

    def text(self, path):
        with open(os.path.join(self.root, path), encoding="utf-8") as f:
            return f.read()

    def toml(self, path):
        return tomllib.loads(self.text(path)) if os.path.exists(os.path.join(self.root, path)) else {}

    def violation(self, rule, path, text, needle=None):
        """Notes a violation at the first line that contains `needle`."""
        lines = self.text(path).split("\n") if needle else []
        line = next((n for n, content in enumerate(lines, 1) if needle in content), 1)
        self.found.append(f"{path}:{line}: {rule}: {text}")

    def manifests(self):
        """The manifests of all crates, by the name of the crate."""
        found = {}
        for folder in sorted(os.listdir(os.path.join(self.root, "crates"))):
            path = f"crates/{folder}/Cargo.toml"
            if os.path.exists(os.path.join(self.root, path)):
                manifest = self.toml(path)
                found[manifest["package"]["name"]] = path, manifest
        return found


def check_lints(tree, manifests):
    workspace = tree.toml("Cargo.toml").get("workspace", {}).get("lints", {})
    rows = {row["name"]: row for row in tree.toml("registries/unsafe.toml").get("crate", [])}
    for name, (path, manifest) in manifests.items():
        lints = manifest.get("lints", {})
        lints = workspace if lints.get("workspace") else lints
        if lints.get("rust", {}).get("unsafe_code") == "forbid":
            if name in rows:
                tree.violation("stale", "registries/unsafe.toml", f"{name} forbids unsafe code and needs no row", f'"{name}"')
            continue
        if name not in rows:
            tree.violation("lints", path, f"{name} does not forbid unsafe code and has no row in registries/unsafe.toml", "unsafe_code")
        for tool, lint in (("rust", "unsafe_op_in_unsafe_fn"), ("clippy", "undocumented_unsafe_blocks")):
            if lints.get(tool, {}).get(lint) not in ("deny", "forbid"):
                tree.violation("lints", path, f"a boundary crate denies {lint}", "[lints")
    for name in rows.keys() - manifests.keys():
        tree.violation("stale", "registries/unsafe.toml", f"there is no crate {name}", f'"{name}"')
    check_rows(tree, "registries/unsafe.toml", rows, ("why", "substitute"))


def check_rows(tree, path, rows, wanted):
    for name, row in rows.items():
        for key in wanted:
            if not row.get(key):
                tree.violation("rows", path, f"the row of {name} does not say `{key}`", f'"{name}"')


def outside(manifest):
    """The crates from outside that a manifest names, and whether they are for tests only."""
    parts = [manifest, *manifest.get("target", {}).values()]
    for part in parts:
        for section, tests in (("dependencies", False), ("build-dependencies", False), ("dev-dependencies", True)):
            for name, wanted in part.get(section, {}).items():
                wanted = wanted if isinstance(wanted, dict) else {}
                if "path" not in wanted:
                    yield wanted.get("package", name), tests


def check_deps(tree, manifests):
    registry = tree.toml("registries/deps.toml")
    rows, indirect = {row["name"]: row for row in registry.get("crate", [])}, set(registry.get("indirect", []))
    used, locked = set(), set()
    for path, manifest in manifests.values():
        for name, tests in outside(manifest):
            used.add(name)
            if name not in rows:
                tree.violation("deps", path, f"{name} has no row in registries/deps.toml", name)
            elif rows[name].get("tests_only") and not tests:
                tree.violation("deps", path, f"{name} is registered for tests only", name)
    for name in rows.keys() - used:
        tree.violation("stale", "registries/deps.toml", f"no crate uses {name}", f'"{name}"')
    check_rows(tree, "registries/deps.toml", rows, ("why", "exit"))
    for lock in ["Cargo.lock"] + [os.path.dirname(path) + "/Cargo.lock" for path, _ in manifests.values()]:
        packages = tree.toml(lock).get("package", [])
        for package in packages:
            name = package["name"]
            if "source" in package and name not in locked:
                locked.add(name)
                if name not in rows and name not in indirect and name not in used:
                    users = [other["name"] for other in packages if name in (one.split()[0] for one in other.get("dependencies", []))]
                    tree.violation("deps", lock, f"{name} is new in the graph, through {' and '.join(users)}. If that is fine, add it to `indirect`",
                                   f'name = "{name}"')
            if NEVER.fullmatch(package["name"]):
                tree.violation("never", lock, f"{name} is in the graph", f'name = "{name}"')
    for name in sorted(indirect - locked):
        tree.violation("stale", "registries/deps.toml", f"{name} is not in the graph", f'"{name}"')


def check_pin(tree):
    pin = tree.toml("rust-toolchain.toml")["toolchain"]["channel"]
    if not re.fullmatch(r"nightly-\d{4}-\d\d-\d\d", pin):
        return tree.violation("pin", "rust-toolchain.toml", f"{pin} is not one dated nightly", "channel")
    for folder, folders, files in os.walk(tree.root):
        folders[:] = [name for name in folders if not name.startswith((".", "target", "__"))]
        for name in files:
            path = os.path.relpath(os.path.join(folder, name), tree.root)
            if name in HISTORY or not name.endswith((".rs", ".py", ".sh", ".toml", ".md")):
                continue
            for other in sorted(set(re.findall(r"nightly-\d{4}-\d\d-\d\d", tree.text(path))) - {pin}):
                tree.violation("pin", path, f"{other}, but the pin is {pin}", other)
    # rust-toolchain.toml says in a comment which rustc the nightly has.
    said = re.search(re.escape(pin) + r" is rustc (\S+) \((\w+) ", tree.text("rust-toolchain.toml"))
    igor = "crates/frc-igor/src/main.rs"
    expected = re.search(r'const PIN: &str = "(\S+) \((\w+)\)"', tree.text(igor)) if os.path.exists(os.path.join(tree.root, igor)) else None
    if not said:
        tree.violation("pin", "rust-toolchain.toml", f"no comment says which rustc {pin} is", "channel")
    elif expected and not (said[1] == expected[1] and expected[2].startswith(said[2])):
        tree.violation("pin", igor, f"Igor expects {expected[1]} ({expected[2][:9]}), and {pin} is {said[1]} ({said[2]})", "const PIN")


def check(root):
    tree = Tree(root)
    manifests = tree.manifests()
    check_lints(tree, manifests)
    check_deps(tree, manifests)
    check_pin(tree)
    return tree.found, len(manifests)


def main():
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    found, crates = check(root)
    print("\n".join(found) or f"{crates} crates agree with the registries")
    sys.exit(bool(found))


if __name__ == "__main__":
    main()
