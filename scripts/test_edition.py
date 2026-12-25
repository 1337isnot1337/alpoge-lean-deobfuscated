"""Run with python3 -m unittest discover -s scripts."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import tomllib
import unittest
from unittest.mock import patch

import check
import edition
import routes


class LakeOptionsTest(unittest.TestCase):
    def test_original_library_options(self):
        # Calling lean directly bypasses the library settings. In particular,
        # the default pending synthesis depth breaks the examples from #45.
        config = tomllib.loads((edition.ROOT / "lakefile.toml").read_text())
        libs = [lib for lib in config["lean_lib"] if lib.get("srcDir") == "Edition"]
        strict = dict(autoImplicit=False, relaxedAutoImplicit=False, maxSynthPendingDepth=3)
        groups = {"P": strict, "Statements": strict, "R": {}, "Roots.project_zilber_pink": {},
                  "Q": dict(autoImplicit=True, relaxedAutoImplicit=True)}
        groups.update({f"Roots.project_{i:02}": strict for i in range(1, 14)})
        for prefix, expected in groups.items():
            with self.subTest(prefix=prefix):
                matching = [lib for lib in libs if prefix in lib["roots"]]
                self.assertEqual(len(matching), 1)
                self.assertIn(prefix + ".+", matching[0]["globs"])
                self.assertEqual(matching[0].get("leanOptions", {}), expected)


class RecoveryTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.enterContext(patch.object(edition, "EDITION", Path(folder.name).resolve() / "Edition"))
        self.source = b"public import P.M00011\nexample := by\n  exact w000123\n"
        self.module = edition.Module(("a", "b"), "P.M00012", "P.Step", ((3, 2, 4),),
                                     ((b"hLocal", b"w000123"),))
        self.module.path.parent.mkdir(parents=True)
        self.draft = (b"/- Reading edition\nA local step.\n-/\n\n"
                      b"public import P.Base\nexample := by\n    exact hLocal\n")
        self.module.path.write_bytes(self.draft)
        base = edition.Module(("a", "b"), "P.M00011", "P.Base", ())
        self.lib = edition.Library.__new__(edition.Library)
        self.lib.hashes = {("a", "P.M00012"): sha256(self.source).hexdigest()}
        self.lib.inverse = {b"hLocal": b"w999999"}
        self.lib.by_name = {"P.Base": base}
        self.lib.by_source = {(p, base.original): base for p in base.projects}

    def test_counts_only_installed_wraps_once_per_module_and_line(self):
        changes = (("b", 7, 2), ("b", 7, 2), ("b", 8, 4), ("t", 9, 1))
        self.lib.by_name["P.Step"] = edition.Module(("a", "b"), "P.M00012", "P.Step", (), spacing=changes)
        self.lib.by_name["P.End"] = edition.Module(("a",), "P.M00013", "P.End", (), spacing=(("b", 7, 2),))
        self.assertEqual(self.lib.wrap_counts(), (2, 3, 4))

    def test_final_blank_lines_before_trailing_spaces(self):
        edits = (("n", 2, 2), ("t", 2, 1))
        self.assertEqual(edition.undo_spacing(b"theorem\n", edits), b"theorem\n \n\n")
        with self.assertRaisesRegex(ValueError, "final newline"):
            edition.undo_spacing(b"theorem", (("n", 1, 2),))

    def test_local_override_and_alignment(self):
        self.assertEqual(self.lib.recover(self.module), self.source)

    def test_indexed_imports_must_match_the_source(self):
        with self.assertRaisesRegex(ValueError, "Import inventory"):
            self.lib.recover(self.module, {("a", self.module.original): ()})

    def test_private_sources_are_references_not_additional_imports(self):
        source = self.source + b"open private w000123 from\n  P.M00011 P.M00013 in\n"
        other = edition.Module(("a", "b"), "P.M00013", "P.X.Other", ())
        self.lib.by_name["P.Base"].path.write_bytes(b"")
        other.path.parent.mkdir(parents=True)
        other.path.write_bytes(b"private theorem hLocal : True := trivial\n")
        self.lib.by_name[other.reading] = other
        for project in other.projects:
            self.lib.by_source[project, other.original] = other
        self.lib.hashes["a", self.module.original] = sha256(source).hexdigest()
        self.module.path.write_bytes(self.draft + b"open private hLocal from\n  P.Base P.X.Other in\n")
        graph = {(p, self.module.original): ((p, "P.M00011"),) for p in self.module.projects}
        self.assertEqual(self.lib.recover(self.module, graph), source)

        # Exact source recovery alone accepts two different local readings of w000123.
        other.path.write_bytes(b"private theorem anotherName : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "Unresolved open private.*hLocal"):
            self.lib.recover(self.module, graph)

    def test_wrong_variant_even_when_import_spelling_matches(self):
        self.lib.by_source["b", "P.M00011"] = edition.Module(("b",), "P.M00011", "P.Other", ())
        with self.assertRaisesRegex(ValueError, "wrong version"):
            self.lib.recover(self.module)

    def test_multiple_wraps_and_trailing_spaces(self):
        body = b"f\n  x\n    y\ng\n  z\n"
        edits = (("b", 1, 2), ("b", 1, 4), ("t", 1, 1), ("b", 2, 2))
        self.assertEqual(edition.undo_spacing(body, edits), b"f x y \ng z\n")
        with self.assertRaisesRegex(ValueError, "continuation"):
            edition.undo_spacing(body, (("b", 1, 7),))

    def test_source_lines_with_header_and_wraps(self):
        module = edition.Module(self.module.projects, self.module.original, self.module.reading,
                                self.module.changes, self.module.aliases, (("b", 2, 2), ("b", 2, 4)))
        module.path.write_bytes(self.draft.replace(b"example := by", b"example\n  :=\n    by"))
        self.assertEqual(self.lib.reading_lines(module, 2), (6, [b"example", b"  :=", b"    by"]))
        self.assertEqual(self.lib.reading_lines(module, 3), (9, [b"    exact hLocal"]))
        with self.assertRaisesRegex(ValueError, "between 1 and 3"):
            self.lib.reading_lines(module, 4)

    def test_guide_citation_includes_all_continuation_lines(self):
        module = edition.Module(self.module.projects, self.module.original, self.module.reading,
                                self.module.changes, self.module.aliases, (("b", 2, 2),))
        module.path.write_bytes(self.draft.replace(b"example := by", b"example\n  := by"))
        self.lib.by_name[module.reading] = module
        guide = edition.EDITION.parent / "Guides" / "Part" / "Example.md"
        guide.parent.mkdir(parents=True)
        link = "../../Edition/P/Step.lean"
        guide.write_text(f"[`P.M00012 2`]({link}#L6-L7) and [`P.M00012` 2–3]({link}#L6-L8)")
        check.check_guide_citations(self.lib, guide)
        guide.write_text(f"[P.M00012 3]({link}#L8-L8) [P.M00012 3]({link}#L8)")
        check.check_guide_citations(self.lib, guide)
        for label, fragment in (("P.M00012:2", "#L6"), ("P.M00012 2–3", "#L5-L7"),
                                ("P.M00012 3–2", "#L8-L7"), ("P.M00011 2", "#L6-L7"),
                                ("P.M00012 4", "#L8"), ("P.M00012 1", "")):
            with self.subTest(label=label), self.assertRaisesRegex(SystemExit, "Example.md:1"):
                guide.write_text(f"[{label}]({link}{fragment})")
                check.check_guide_citations(self.lib, guide)

    def test_changed_proof(self):
        self.module.path.write_bytes(self.draft.replace(b"exact", b"apply"))
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            self.lib.recover(self.module)

    def test_verify_rejects_one_changed_proof_among_many(self):
        self.lib.by_name, self.lib.by_source = {}, {}
        for n in range(20, 320):
            raw = f"example := {n}\n".encode()
            module = edition.Module(("a",), f"P.M{n:05}", f"P.Part{n}", ())
            module.path.write_bytes(raw)
            self.lib.by_name[module.reading] = self.lib.by_source["a", module.original] = module
            self.lib.hashes["a", module.original] = sha256(raw).hexdigest()
        self.module.path.unlink()
        with redirect_stdout(StringIO()):
            self.lib.verify()
        changed = self.lib.by_name["P.Part300"].path
        changed.write_bytes(b"example := 0\n")
        with self.assertRaisesRegex(ValueError, "Original hash mismatch in P.Part300"):
            self.lib.verify()

    def test_remaining_code(self):
        self.module.path.write_bytes(self.draft.replace(b"hLocal", b"w000123"))
        with self.assertRaisesRegex(ValueError, "Coded name"):
            self.lib.recover(self.module)

    def test_other_archive_initials_can_have_distinct_local_readings(self):
        raw = b"example := (o097893, o097893, f670928)\n"
        self.module.path.write_bytes(b"example := (slotCount, pointCount, budget)\n")
        row = dict(projects="a", original="P.M00012", reading="P.Step", layout="-",
                   locals="o097893:slotCount o097893:pointCount f670928:budget")
        hashes = {("a", row["original"]): sha256(raw).hexdigest()}
        with patch.object(edition, "tables", return_value=[row]), \
                patch.object(edition, "inventory", return_value=hashes), \
                patch.object(edition, "dictionary", return_value={}):
            lib = edition.Library()
            self.assertEqual(lib.recover(lib.lookup("a", "P.M00012")), raw)
            row["locals"] = "o097893:f670928"
            with self.assertRaisesRegex(ValueError, "Invalid local name"):
                edition.Library()

    def test_numeric_names_scan_dependencies_once_and_skip_header_and_substrings(self):
        root, dep = ("a", self.module.original), ("a", "P.M00011")
        self.lib.by_source[root] = self.module
        self.module.path.write_bytes(self.draft.replace(b"A local step.", b"Compare o097893.")
                                     .replace(b"hLocal", b"m768693"))
        path = self.lib.by_source[dep].path
        path.write_bytes(b"def f670928 := 1\n#check Foo.o097893\n#check fn123456\n")
        self.lib.hashes[dep] = sha256(path.read_bytes()).hexdigest()
        self.assertEqual(list(routes.numeric_names(self.lib, {root: [dep, dep], dep: []}, root)),
                         [(self.module.path, 7, "m768693"), (path, 1, "f670928"), (path, 2, "o097893")])

    def test_only_registered_qualification_is_undone(self):
        body = b"F.translate_zero translate_zero G.F.translate_zero F.translate_zero_extra"
        self.assertEqual(
            edition.restore_names(body, {b"F": b"v000005"}, {b"F.translate_zero": b"w000001"}),
            b"w000001 translate_zero G.v000005.translate_zero v000005.translate_zero_extra",
        )

    def test_field_and_local_proof_can_share_an_archive_spelling(self):
        row = dict(projects="a", original="P.M00012", reading="P.Step", layout="-",
                   locals="w000123:fieldBound w000123:hBound")
        raw = b"example := { w000123 := w000123 }\n"
        self.module.path.write_bytes(b"example := { fieldBound := hBound }\n")
        hashes = {("a", "P.M00012"): sha256(raw).hexdigest()}
        with patch.object(edition, "tables", return_value=[row]), \
                patch.object(edition, "inventory", return_value=hashes), \
                patch.object(edition, "dictionary", return_value={}):
            lib = edition.Library()
            self.assertEqual(lib.recover(lib.lookup("a", "P.M00012")), raw)
            row["locals"] = "w000123:fieldBound w000124:fieldBound"
            with self.assertRaisesRegex(ValueError, "Repeated local name"):
                edition.Library()

    def test_generated_identifiers_and_token_boundaries(self):
        inverse = {b"Parent": b"v000001", b"add_comm_step": b"w000002"}
        text = b"x.toParent add_comm_step_assoc hParent Parent' ParentX"
        recovered = b"x.tov000001 w000002_assoc hParent v000001' ParentX"
        self.assertEqual(edition.restore_names(text, inverse), recovered)

    def test_generated_fintype_instance(self):
        inverse = {b"Frames2": b"v249888", b"instFintypeOther": b"w000001", b"Other": b"v000002"}
        text = b"X.instFintypeFrames2 instFintypeOther instFintypeFrames2Extra"
        recovered = b"X.instFintypeV249888 w000001 instFintypeFrames2Extra"
        self.assertEqual(edition.restore_names(text, inverse), recovered)

    def test_generated_identifiers_follow_local_aliases_after_exact_matches(self):
        inverse = {b"Parent": b"v000001", b"toSpecial": b"w000005"}
        aliases = {b"Parent": b"v000002", b"step": b"w000003", b"Special": b"v000004"}
        text = b"x.toParent step_assoc toSpecial step_assoc_extra toUnknown"
        recovered = b"x.tov000002 w000003_assoc w000005 step_assoc_extra toUnknown"
        self.assertEqual(edition.restore_names(text, inverse, aliases), recovered)


class ImportPathTest(unittest.TestCase):
    def test_shortest_route_ignores_long_detour_and_unrelated_target(self):
        a, b, c, d, z = [("p", k) for k in "ABCDZ"]
        graph = {a: [b, d], b: [c], c: [d], d: [], z: [d]}
        self.assertEqual(routes.route(graph, "p", "A", "D"), [a, d])
        with self.assertRaisesRegex(ValueError, "No import path"):
            routes.route(graph, "p", "A", "Z")
