import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_examples

from check_examples import examples, plan


class ExamplePlanTests(unittest.TestCase):
    def test_subspace_imports_ignore_documentation(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "Example"
            folder.mkdir()
            (folder / "Check.lean").write_text(
                "/- Header /- citation -/\nimport Old.Proof\n-/\n"
                "public import EffectiveSubspace\nimport Batteries.Tactic.OpenPrivate\n"
                "/-! Downstream modules may\nimport this file directly.\n-/\n"
            )
            targets, _ = plan(folder)
            self.assertEqual(targets, ["Batteries.Tactic.OpenPrivate", "EffectiveSubspace"])

    def test_header_with_imports_does_not_hide_later_comments(self):
        source = (b"/- Reading edition\nimport Hidden\n-/\nimport First\n"
                  b"/- Outer /- More -/\nimport AlsoHidden\n-/\nimport Last\n")
        self.assertEqual(check_examples.imports(source), ["First", "Last"])

    def test_shared_helper_and_all_import(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "Windows"
            folder.mkdir()
            (folder / "CheckA.lean").write_text("import all Windows.A\nimport all P.X.Y\n")
            (folder / "CheckB.lean").write_text("import Windows.Helper\nimport Lean\n")
            (folder / "A.lean").write_text("module\npublic import Windows.Helper\n")
            (folder / "Helper.lean").write_text("import Mathlib.Data.Nat.Basic\n")
            (folder / "Unused.lean").write_text("import P.Huge\n")
            targets, files = plan(folder)
            self.assertEqual(targets, ["Mathlib.Data.Nat.Basic", "P.X.Y"])
            order = [file.stem for file, _ in files]
            self.assertCountEqual(order, ["CheckA", "CheckB", "A", "Helper"])
            self.assertLess(order.index("Helper"), order.index("A"))
            self.assertLess(order.index("A"), order.index("CheckA"))
            self.assertLess(order.index("Helper"), order.index("CheckB"))

    def test_example_imports_root_file_and_lake_library(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "Bounds"
            folder.mkdir()
            check = folder / "Check.lean"
            check.write_text("import Bounds\n")
            root = folder.with_suffix(".lean")
            root.write_text("import RationalAbc.Reduction\nimport EffectiveRoth\nimport Bounds.Helper\n")
            helper = folder / "Helper.lean"
            helper.write_text("import Lean\n")
            targets, files = plan(folder)
            self.assertEqual(targets, ["EffectiveRoth", "RationalAbc.Reduction"])
            self.assertEqual(files, [(file, folder.parent) for file in [helper, root, check]])

    def test_notes_use_full_directory_for_imports_and_object_paths(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "Notes" / "Slope"
            folder.mkdir(parents=True)
            proof = folder / "Estimate.lean"
            proof.write_text("import Mathlib.Data.Real.Basic\n")
            check = folder / "Check.lean"
            check.write_text("import Notes.Slope.Estimate\nimport all P.X.Y\n")
            legacy = root / "Flat"
            legacy.mkdir()
            (legacy / "Check.lean").touch()
            self.assertEqual(examples(root), ["Flat", "Notes/Slope"])
            targets, files = plan(folder)
            self.assertEqual(targets, ["Mathlib.Data.Real.Basic", "P.X.Y"])
            self.assertEqual(files, [(proof, root), (check, root)])

    def test_record_includes_transitive_edition_import_and_rejects_mid_run_edits(self):
        with TemporaryDirectory() as tmp, patch.object(check_examples, "ROOT", Path(tmp)):
            root = Path(tmp)
            folder = root / "Example"
            folder.mkdir()
            (folder / "Check.lean").write_text("import all P.A\n")
            library = root / "Edition/P"
            library.mkdir(parents=True)
            (library / "A.lean").write_text("public import P.B\n")
            source = library / "B.lean"
            source.write_text("import Mathlib\n")
            for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
                (root / f).touch()
            (root / "data").mkdir()
            (root / "data/example-checks.tsv").write_text("example\tinputs_sha256\n")
            before = check_examples.fingerprint(folder)
            check_examples.record("Example", before)
            self.assertEqual(check_examples.check_records(), 1)
            source.write_text("import Mathlib\ndef bound := 4\n")
            with self.assertRaisesRegex(ValueError, "Inputs changed"):
                check_examples.record("Example", before)
            with self.assertRaisesRegex(ValueError, "Stale example"):
                check_examples.check_records()

    def test_sibling_import_and_missing_source(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "Example"
            folder.mkdir()
            (folder / "Check.lean").write_text("import Bound\n")
            with self.assertRaisesRegex(ValueError, "Missing import Bound"):
                plan(folder)
            helper = folder / "Bound.lean"
            helper.write_text("import Mathlib\n")
            _, files = plan(folder)
            self.assertEqual(files[0], (helper, folder))


@unittest.skipUnless(shutil.which("lean"), "needs the Lean toolchain")
class ReplayTest(unittest.TestCase):
    def test_incomplete_proofs_cannot_replace_a_successful_record(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for directory in ("scripts", "data", "Example"):
                (root / directory).mkdir()
            for path in ("scripts/check_examples.py", "scripts/inventory.py", "scripts/workers.py",
                         "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                shutil.copyfile(check_examples.ROOT / path, root / path)
            ledger = root / "data/example-checks.tsv"
            ledger.write_text("example\tinputs_sha256\n")
            proof = root / "Example/Proof.lean"
            check = root / "Example/Check.lean"
            proof.write_text("-- set_option warn.sorry false\nexample : True := trivial\n")
            check.write_text("import Example.Proof\n")
            # This fixture only imports Lean core. Give it an isolated path so
            # running the tests in a fresh checkout never downloads Mathlib.
            command = [sys.executable, str(root / "scripts/check_examples.py"),
                       "Example", "--record"]

            def run():
                return subprocess.run(command, cwd=root, capture_output=True, text=True,
                                      env={**os.environ, "LEAN_PATH": str(root)})

            result = run()
            self.assertEqual(result.returncode, 0, result.stderr)
            before = ledger.read_bytes()
            self.assertIn(b"Example\t", before)
            for code in ("example : True := sorry", "example : True := by admit",
                         "set_option warn.sorry false in\nexample : True := sorry",
                         "set_option maxHeartbeats 0 in set_option warn.sorry false in\n"
                         "example : True := sorry"):
                with self.subTest(code=code):
                    proof.write_text(code + "\n")
                    result = run()
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("sorry", result.stdout + result.stderr)
                    self.assertEqual(ledger.read_bytes(), before)
