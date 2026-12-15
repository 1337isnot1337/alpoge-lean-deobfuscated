"""Run with python3 -m unittest discover -s scripts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_abc


class WeightedCountTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name).resolve()
        self.enterContext(patch.object(check_abc, "ROOT", root))
        self.enterContext(patch.object(check_abc, "WEIGHT_MODULES", ("P.M00001",)))
        (root / "data").mkdir()
        self.table = root / "data/weighted-count.tsv"
        (root / "Draft.lean").write_text(
            "/-!\nnamespace Example\n-/\nnamespace Reading\nsection\nend\n"
            "private noncomputable def Coord.step := 1\nend Reading\n"
        )
        self.source = ("namespace A.B\nnamespace Inner\nsection Aux\nend Aux\n"
                       "private noncomputable def step := 1\nend Inner\nend A.B\n")

    def pairs(self, **changes):
        row = dict(project="project-11", source_module="P.M00001", source_line="5",
                   source_name="A.B.Inner.step", kind="def", reading_name="Reading.Coord.step",
                   reading_file="Draft.lean", reading_line="7")
        row.update(changes)
        self.table.write_text("\t".join(row) + "\n" + "\t".join(row.values()) + "\n")
        return check_abc.declaration_pairs(lambda _: self.source)

    def test_namespaces_and_sections(self):
        self.assertEqual(self.pairs(), ["(`A.B.Inner.step, `Reading.Coord.step)"])

    def test_root_qualified_declaration(self):
        source = ("namespace A.B\nsection Aux\nnamespace C\n"
                  "theorem _root_.X.y : True := trivial\n"
                  "def X.z := 1\nend C\nend Aux\nend A.B\n")
        index = check_abc.declarations("A.lean", source)
        self.assertEqual(index, {"4": ("theorem", "X.y"), "5": ("def", "A.B.C.X.z")})
        for stale in ("A.B.C.X.y", "A.B.C._root_.X.y", "_root_.X.y"):
            with self.subTest(name=stale), self.assertRaisesRegex(SystemExit, "found theorem X.y"):
                check_abc.check_reference(index, "A.lean", "4", "theorem", stale)

    def test_class_in_namespace(self):
        source = "namespace A\nclass Params where\n  size : Nat\nend A\n"
        self.assertEqual(check_abc.declarations("A.lean", source), {"2": ("class", "A.Params")})

    def test_inductive_in_namespace(self):
        source = "namespace A\ninductive Atom (ι : Type)\n  | leaf (i : ι)\nend A\n"
        self.assertEqual(check_abc.declarations("A.lean", source), {"2": ("inductive", "A.Atom")})

    def test_structure_and_namespace(self):
        source = ("namespace A\nstructure Law where\n  unit : Nat\n"
                  "namespace Law\ntheorem holds : True := trivial\nend Law\nend A\n")
        self.assertEqual(check_abc.declarations("A.lean", source),
                         {"2": ("structure", "A.Law"), "5": ("theorem", "A.Law.holds")})

    def test_named_instances_only(self):
        source = ("namespace A\n"
                  "noncomputable instance (priority := high) slotEq (α : Type) : DecidableEq α := Classical.decEq _\n"
                  "local instance (priority := high) other : Inhabited Nat := ⟨0⟩\n"
                  "instance : Inhabited Nat := ⟨0⟩\n"
                  "instance (priority := high) : Inhabited Nat := ⟨0⟩\n"
                  "instance (n : Nat) : Inhabited Nat := ⟨n⟩\n"
                  "instance {α : Type} [Inhabited α] : Inhabited (List α) := ⟨[]⟩\n"
                  "end A\n")
        self.assertEqual(check_abc.declarations("A.lean", source),
                         {"2": ("instance", "A.slotEq"), "3": ("instance", "A.other")})

    def test_wrong_namespace_with_matching_suffix(self):
        with self.assertRaisesRegex(SystemExit, r"P.M00001:5: .*found def A.B.Inner.step"):
            self.pairs(source_name="A.B.Other.step")
        with self.assertRaisesRegex(SystemExit, r"Draft.lean:7: .*found def Reading.Coord.step"):
            self.pairs(reading_name="Other.Coord.step")

    def test_invalid_lines(self):
        for column in ["source_line", "reading_line"]:
            for line in ["0", "-1", "-2", "", "seven", "2", "999"]:
                with self.subTest(column=column, line=line), self.assertRaisesRegex(
                    SystemExit, "positive declaration line|no declaration"
                ):
                    self.pairs(**{column: line})

    def test_non_project_file(self):
        for file in ("../Other.lean", "data/weighted-count.tsv"):
            with self.subTest(file=file), self.assertRaisesRegex(SystemExit, "project Lean file"):
                self.pairs(reading_file=file)

    def test_mismatched_end(self):
        self.source = self.source.replace("end Aux", "end Inner")
        with self.assertRaisesRegex(SystemExit, "P.M00001:4: unmatched end Inner"):
            self.pairs()

    def test_partial_map_checks_names_and_allows_unmapped_declarations(self):
        self.pairs()
        partial = self.table.with_name("elimination.tsv")
        partial.write_text(self.table.read_text())
        source = self.source + "theorem other : True := trivial\n"
        pairs = check_abc.checked_pairs(lambda _: source, partial.name)
        self.assertEqual(pairs, ["(`A.B.Inner.step, `Reading.Coord.step)"])
        partial.write_text(partial.read_text().replace("A.B.Inner.step", "Other.Inner.step"))
        with self.assertRaisesRegex(SystemExit, "found def A.B.Inner.step"):
            check_abc.checked_pairs(lambda _: source, partial.name)

    def test_partial_map_rejects_repeated_sources(self):
        self.pairs()
        partial = self.table.with_name("elimination.tsv")
        partial.write_text(self.table.read_text() + self.table.read_text().splitlines(True)[1])
        with self.assertRaisesRegex(SystemExit, "Repeated source"):
            check_abc.checked_pairs(lambda _: self.source, partial.name)
