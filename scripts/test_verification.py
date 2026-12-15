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
            "project-10/P.M16585",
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
