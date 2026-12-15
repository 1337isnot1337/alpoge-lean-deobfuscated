"""Tests for the source-only parts of the SzpiroRationals check."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import unittest
from unittest.mock import patch

import check_szpiro


DOCSTRING = "/-- The Kodaira symbols `Iₙ`, `II`, `III`, `IV`, `Iₙ*`, `IV*`, `III*` and `II*`. -/"


class SzpiroTableTest(unittest.TestCase):
    def test_module_syntax_is_removed(self):
        source = ("module\npublic import P.M44073\n\n@[expose] public section\npublic section\n"
                  "namespace w\npublic theorem t : True := trivial\nend w\n")
        text = check_szpiro.replay_text(source)
        self.assertNotIn("public", text)
        self.assertNotIn("module", text)
        self.assertIn("theorem t : True := trivial", text)

    def test_repository_table_matches_reading_files(self):
        readings = check_szpiro.check_reading_side(check_szpiro.table_rows())
        self.assertIn("SzpiroRationals.invariantPowerBound_of_radicalPowerBound", readings)

    def test_out_of_range_source_is_rejected(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(check_szpiro.ROOT / "SzpiroRationals", root / "SzpiroRationals")
            shutil.copytree(check_szpiro.ROOT / "RationalAbc", root / "RationalAbc")
            text = (check_szpiro.ROOT / "SzpiroRationals.lean").read_text(encoding="utf-8")
            (root / "SzpiroRationals.lean").write_text(
                text + "\n-- Project 10 · P.M63382 · lines 100–999\n", encoding="utf-8")
            with patch.object(check_szpiro, "ROOT", root):
                with self.assertRaises(SystemExit):
                    check_szpiro.check_reading_side(check_szpiro.table_rows())

    def test_size_root_excerpt_drops_the_unreplayed_namespace(self):
        excerpt = next(e for e in check_szpiro.EXCERPTS if e["module"] == "P.M66928")
        lines = [""] * 15
        lines[8] = "namespace w387988"
        lines[10] = ("open w351061 w439130.w759970 Real Module NumberField Height UpperHalfPlane "
                     "CongruenceSubgroup")
        lines[11] = "open scoped MatrixGroups ModularForm Classical"
        lines[13] = "noncomputable def w707298 (ε K : ℝ) (N : ℕ) : ℝ :="
        lines[14] = "  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))"
        text = check_szpiro.excerpt_text(excerpt, "\n".join(lines))
        self.assertNotIn("w439130", text)
        self.assertIn("noncomputable def w707298", text)
        lines[10] = "open w351061 Real"
        with self.assertRaises(SystemExit):
            check_szpiro.excerpt_text(excerpt, "\n".join(lines))

    def test_constructors_use_reading_names(self):
        text = check_szpiro.rename_constructors(
            "  | w316087 n => max n 1\n  | .w401001 0 => p\nκ ≠ .w316087 n\nw594332.w514445")
        self.assertEqual(text, "  | .typeI n => max n 1\n  | .typeIStar 0 => p\nκ ≠ .typeI n\n"
                               "w594332.w514445")

    NAMES = ["w316087 (n : ℕ)", "w795114", "w832021", "w312668", "w401001 (n : ℕ)",
             "w164508", "w254273", "w977806"]

    def shared_source(self, constructors):
        lines = [""] * 12 + ["inductive w594332 where"] + [f"  | {c}" for c in constructors]
        return "\n".join(lines)

    def assert_reading_rejected(self, old, new):
        """Edit the reading inductive in a copy of the repository and expect a rejection."""
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reading = root / check_szpiro.INDUCTIVE_FILE
            reading.parent.mkdir(parents=True)
            text = (check_szpiro.ROOT / check_szpiro.INDUCTIVE_FILE).read_text(encoding="utf-8")
            self.assertIn(old, text)
            reading.write_text(text.replace(old, new, 1), encoding="utf-8")
            with patch.object(check_szpiro, "ROOT", root):
                with self.assertRaises(SystemExit):
                    check_szpiro.shared_inductive(self.shared_source(self.NAMES))

    def test_only_the_expected_inductive_row_is_accepted(self):
        rows = check_szpiro.table_rows()
        check_szpiro.check_inductive_rows(rows)
        extra = dict(rows[0], kind="inductive")
        with self.assertRaises(SystemExit):
            check_szpiro.check_inductive_rows(rows + [extra])
        with self.assertRaises(SystemExit):
            check_szpiro.check_inductive_rows([r for r in rows if r["kind"] != "inductive"])
        moved = [dict(r, source_line="14") if r["kind"] == "inductive" else r for r in rows]
        with self.assertRaises(SystemExit):
            check_szpiro.check_inductive_rows(moved)

    def test_inductive_is_shared_after_rename(self):
        self.assertEqual(check_szpiro.shared_inductive(self.shared_source(self.NAMES)),
                         "abbrev w594332 := SzpiroRationals.KodairaSymbol")

    def test_changed_source_inductive_is_rejected(self):
        names = self.NAMES
        variants = {
            "permuted order": names[:1] + names[2:3] + names[1:2] + names[3:],
            "changed argument type": ["w316087 (n : ℤ)"] + names[1:],
            "missing constructor": names[:-1] + [""],
        }
        for label, variant in variants.items():
            with self.subTest(label), self.assertRaises(SystemExit):
                check_szpiro.shared_inductive(self.shared_source(variant))

    def test_changed_reading_inductive_is_rejected(self):
        cases = {
            "constructor after a blank line": ("  | typeIIStar\n", "  | typeIIStar\n\n  | typeV\n"),
            "attribute above the header": ("inductive KodairaSymbol where",
                                           "@[simp]\ninductive KodairaSymbol where"),
            "modifier on the header": ("inductive KodairaSymbol where",
                                       "private inductive KodairaSymbol where"),
            "deriving after a blank line": ("  | typeIIStar\n", "  | typeIIStar\n\n  deriving DecidableEq\n"),
            "deriving at column 0": ("  | typeIIStar\n", "  | typeIIStar\nderiving DecidableEq\n"),
            "separate attribute command": ("variable {p : ℕ}",
                                           "attribute [simp] KodairaSymbol\n\nvariable {p : ℕ}"),
            "permuted order": ("  | typeII\n  | typeIII\n", "  | typeIII\n  | typeII\n"),
            "changed argument type": ("  | typeI (n : ℕ)", "  | typeI (n : ℤ)"),
            "extra constructor": ("  | typeIIStar\n", "  | typeIIStar\n  | typeV\n"),
            "missing constructor": ("  | typeIIIStar\n  | typeIIStar\n", "  | typeIIIStar\n"),
            "attribute after the docstring": (DOCSTRING, DOCSTRING + " @[class] -- -/"),
            # Without `@[`, so that only the rule on the docstring line applies.
            "modifier after the docstring": (DOCSTRING, DOCSTRING + " private -- -/"),
            "indented attribute": ("variable {p : ℕ}",
                                   "  attribute [simp] KodairaSymbol\n\nvariable {p : ℕ}"),
            "two-line deriving instance": ("variable {p : ℕ}",
                                           "deriving instance DecidableEq\n  for KodairaSymbol\n\n"
                                           "variable {p : ℕ}"),
            "open in attribute": ("variable {p : ℕ}",
                                  "open Lean in attribute [simp] KodairaSymbol\n\nvariable {p : ℕ}"),
            "instance declaration": ("variable {p : ℕ}",
                                     "instance : Inhabited KodairaSymbol := ⟨.typeII⟩\n\n"
                                     "variable {p : ℕ}"),
            "attribute on a later declaration": ("def HasCuspAtOrigin", "@[simp] def HasCuspAtOrigin"),
        }
        for label, (old, new) in cases.items():
            with self.subTest(label):
                self.assert_reading_rejected(old, new)


@unittest.skipUnless(shutil.which("lake"), "needs the Lean toolchain")
class InductiveComparisonTest(unittest.TestCase):
    """Run the Lean comparison of the two inductive declarations on small variants."""
    SOURCE = ["w316087 (n : Nat)", "w795114", "w832021", "w312668", "w401001 (n : Nat)",
              "w164508", "w254273", "w977806"]
    READING = ["typeI (n : Nat)", "typeII", "typeIII", "typeIV", "typeIStar (n : Nat)",
               "typeIVStar", "typeIIIStar", "typeIIStar"]

    def compare(self, reading):
        code = "\n".join([
            "import Lean", "namespace OriginalKodaira", "inductive w594332 where",
            *(f"  | {c}" for c in self.SOURCE), "end OriginalKodaira",
            "namespace SzpiroRationals", "inductive KodairaSymbol where",
            *(f"  | {c}" for c in reading), "end SzpiroRationals",
            check_szpiro.inductive_comparison()])
        return subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True,
                              capture_output=True, cwd=check_szpiro.ROOT).returncode

    def test_equal_inductives_match(self):
        self.assertEqual(self.compare(self.READING), 0)

    def test_changed_inductives_are_rejected(self):
        r = self.READING
        cases = {
            "permuted order": r[:1] + r[2:3] + r[1:2] + r[3:],
            "changed argument type": ["typeI (n : Int)"] + r[1:],
            "extra argument": ["typeI (n : Nat) (m : Nat)"] + r[1:],
            "extra constructor": r + ["typeV"],
            "missing constructor": r[:-1],
            "recursive constructor": r[:-1] + ["typeIIStar (k : KodairaSymbol)"],
            "renamed constructor": r[:-1] + ["typeX"],
        }
        for label, reading in cases.items():
            with self.subTest(label):
                self.assertNotEqual(self.compare(reading), 0)


if __name__ == "__main__":
    unittest.main()
