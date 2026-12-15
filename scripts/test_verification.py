"""Regression tests for stale module checks in source-only CI."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verification


class ProjectTest(unittest.TestCase):
    def test_module_labels_separate_reused_numbers(self):
        self.assertEqual(verification.source_key("P.M86726"), ("project-11", "P.M86726"))
        self.assertEqual(verification.source_key("project-10/P.M86726"), ("project-10", "P.M86726"))

    def test_szpiro_only_counts_complete_modules(self):
        modules = verification.groups("szpiro-rationals")
        self.assertEqual(set(modules), {
            "project-10/P.M86726", "project-10/P.M72165",
            "project-10/P.M15763", "project-10/P.M63382",
            "project-10/P.M15595", "project-10/P.M93117",
            "project-10/P.M47223", "project-10/P.M45237", "project-10/P.M21472",
            "project-10/P.M16585", "project-10/P.M75345",
        })


class EvidenceTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.start_patch = patch.object(verification, "ROOT", self.root)
        self.start_patch.start()
        self.addCleanup(self.start_patch.stop)
        for item in ("lean-toolchain", "lake-manifest.json", "Reading.lean"):
            (self.root / item).write_text(item)
        self.mapped = [{"reading_file": "Reading.lean", "source_line": "3", "kind": "theorem"}]

    def test_changed_inputs_require_replay(self):
        def digest():
            return verification.fingerprint("source", self.mapped, "review")

        before = digest()
        for item in ("lean-toolchain", "lake-manifest.json", "Reading.lean"):
            with self.subTest(item=item):
                file = self.root / item
                file.write_text(item + " changed")
                self.assertNotEqual(before, digest())
                file.write_text(item)
        self.assertNotEqual(before, verification.fingerprint("source", self.mapped, "edited review"))
        self.assertNotEqual(before, verification.fingerprint("changed source", self.mapped, "review"))
        self.mapped[0]["source_line"] = "4"
        self.assertNotEqual(before, digest())

    def test_transitive_helper_requires_replay(self):
        (self.root / "Reading.lean").write_text("import Helper\nimport Mathlib\n")
        (self.root / "Helper.lean").write_text("import Detail.Lemma\n")
        (self.root / "Detail").mkdir()
        leaf = self.root / "Detail/Lemma.lean"
        leaf.write_text("theorem result : True := trivial")
        before = verification.fingerprint("source", self.mapped, "review")
        leaf.write_text("theorem result : True := by trivial")
        self.assertNotEqual(before, verification.fingerprint("source", self.mapped, "review"))

    def test_duplicate_reviews_cannot_inflate_progress(self):
        note = "| P.M12345 | A proof note |\n"
        (self.root / "VERIFICATION.md").write_text(note * 2)
        with self.assertRaisesRegex(SystemExit, "Repeated review"):
            verification.reviews()

    def test_stale_reviews_are_grouped_by_replay(self):
        tables = {"first": {"P.M12345": self.mapped, "P.M12346": self.mapped},
                  "second": {"P.M12347": self.mapped, "P.M12348": self.mapped}}
        records = [verification.record(suite, module, mapped, "source", "original")
                   for suite, table in tables.items() for module, mapped in table.items()]
        notes = {r["module"]: "edited" for r in records}
        notes["P.M12348"] = "original"
        sources = {verification.source_key(module): "source" for module in notes}
        with (patch.object(verification, "SUITES", tables),
              patch.object(verification, "groups", tables.get),
              patch.object(verification, "reviews", return_value=notes),
              patch.object(verification, "rows", return_value=records),
              self.assertRaises(SystemExit) as error):
            verification.check_records(sources, notes)
        first, second = str(error.exception).splitlines()
        self.assertIn("P.M12345, P.M12346", first)
        self.assertIn("replay first", first)
        self.assertIn("P.M12347", second)
        self.assertIn("replay second", second)
        self.assertNotIn("P.M12348", second)
