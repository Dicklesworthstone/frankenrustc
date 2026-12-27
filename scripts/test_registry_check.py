"""Tests of registry_check.py. Run: python3 -m unittest discover scripts"""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from registry_check import check  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIN = "nightly-2030-01-02"
GOOD = {
    "Cargo.toml": '[workspace]\nmembers = ["crates/*"]\n[workspace.lints.rust]\nunsafe_code = "forbid"\n',
    "Cargo.lock": '[[package]]\nname = "asupersync"\nsource = "registry"\ndependencies = [\n "bytes 1.0",\n]\n\n[[package]]\nname = "bytes"\nsource = "registry"\n\n'
                  '[[package]]\nname = "safe"\n',
    "rust-toolchain.toml": f'# {PIN} is rustc 1.200.0-nightly (0123abcd 2030-01-01).\n[toolchain]\nchannel = "{PIN}"\n',
    "crates/safe/Cargo.toml": '[package]\nname = "safe"\n\n[dependencies]\nasupersync = "1"\nedge = { path = "../edge" }\n\n[lints]\nworkspace = true\n',
    "crates/edge/Cargo.toml": '[package]\nname = "edge"\n\n[lints.rust]\nunsafe_code = "allow"\nunsafe_op_in_unsafe_fn = "deny"\n\n'
                              '[lints.clippy]\nundocumented_unsafe_blocks = "deny"\n',
    "crates/frc-igor/src/main.rs": 'const PIN: &str = "1.200.0-nightly (0123abcd4567)";\n',
    "registries/unsafe.toml": '[[crate]]\nname = "edge"\nwhy = "pages"\nsubstitute = "a vector"\n',
    "registries/deps.toml": 'indirect = ["bytes"]\n[[crate]]\nname = "asupersync"\nwhy = "sessions"\nexit = "none"\n',
}


class Registries(unittest.TestCase):
    def seeded(self, path, old, new):
        """What the check says about the good tree after one replacement in one file."""
        self.assertIn(old, GOOD[path])
        with tempfile.TemporaryDirectory() as root:
            for name, text in GOOD.items():
                os.makedirs(os.path.dirname(os.path.join(root, name)), exist_ok=True)
                with open(os.path.join(root, name), "w") as f:
                    f.write(text.replace(old, new) if name == path else text)
            return check(root)[0]

    def test_this_workspace(self):
        self.assertEqual(check(ROOT)[0], [])

    def test_a_good_tree(self):
        self.assertEqual(self.seeded("Cargo.toml", "forbid", "forbid"), [])

    def test_one_defect_per_rule(self):
        for path, old, new, expected in [
            ("registries/unsafe.toml", '"edge"', '"other"', [
                "crates/edge/Cargo.toml:5: lints: edge does not forbid unsafe code and has no row in registries/unsafe.toml",
                "registries/unsafe.toml:2: stale: there is no crate other"]),
            ("crates/edge/Cargo.toml", 'undocumented_unsafe_blocks = "deny"', "", ["crates/edge/Cargo.toml:4: lints: a boundary crate denies undocumented_unsafe_blocks"]),
            ("crates/edge/Cargo.toml", '"allow"', '"forbid"', ["registries/unsafe.toml:2: stale: edge forbids unsafe code and needs no row"]),
            ("registries/unsafe.toml", '"a vector"', '""', ["registries/unsafe.toml:2: rows: the row of edge does not say `substitute`"]),
            ("crates/safe/Cargo.toml", 'asupersync = "1"', 'asupersync = "1"\nserde = "1"', ["crates/safe/Cargo.toml:6: deps: serde has no row in registries/deps.toml"]),
            ("registries/deps.toml", 'exit =', 'tests_only = true\nexit =', ["crates/safe/Cargo.toml:5: deps: asupersync is registered for tests only"]),
            ("crates/safe/Cargo.toml", 'asupersync = "1"', "", ["registries/deps.toml:3: stale: no crate uses asupersync"]),
            ("Cargo.lock", 'name = "safe"', 'name = "tokio-util"', ["Cargo.lock:13: never: tokio-util is in the graph"]),
            ("registries/deps.toml", '"bytes"', "", [
                "Cargo.lock:9: deps: bytes is new in the graph, through asupersync. If that is fine, add it to `indirect`"]),
            ("registries/deps.toml", '"bytes"', '"bytes", "gone"', ["registries/deps.toml:1: stale: gone is not in the graph"]),
            ("rust-toolchain.toml", f'"{PIN}"', '"nightly"', ["rust-toolchain.toml:3: pin: nightly is not one dated nightly"]),
            ("crates/frc-igor/src/main.rs", "0123abcd", "9999abcd", [
                "crates/frc-igor/src/main.rs:1: pin: Igor expects 1.200.0-nightly (9999abcd4), and " + PIN + " is 1.200.0-nightly (0123abcd)"]),
            ("crates/safe/Cargo.toml", "[package]", "# for nightly-2029-01-01\n[package]", [
                "crates/safe/Cargo.toml:1: pin: nightly-2029-01-01, but the pin is " + PIN]),
        ]:
            with self.subTest(path=path, new=new):
                self.assertEqual(self.seeded(path, old, new), expected)


if __name__ == "__main__":
    unittest.main()
