"""Run against real Git changes and a non-cone checkout like CI."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import check_guide_changes as scope


class GuideChecks(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True).strip()

    def commit(self):
        self.git("add", "-A")
        self.git("-c", "user.name=Example", "-c", "user.email=a@example.org",
                 "commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(folder.name)
        self.git("init", "-q")
        self.guide = Path("Guides/Part/Step.md")
        self.guide.parent.mkdir(parents=True)
        self.guide.write_text("Before")
        self.source = Path("Edition/P/Example.lean")
        self.source.parent.mkdir(parents=True)
        self.source.write_text("a\nb\n")
        self.other = self.source.with_name("Other.lean")
        self.other.write_text("unrelated")
        self.base = self.commit()
        self.guide.write_text("[Step](../../Edition/P/Example.lean#L1-L2)")

    def test_existing_guide_fetches_only_referenced_source(self):
        head = self.commit()
        self.git("sparse-checkout", "set", "--no-cone", "/Guides/")
        self.assertFalse(self.source.exists())
        changed = scope.changed_guides(self.base, head)
        self.assertEqual(changed, [self.guide])
        scope.check_links(changed)
        self.assertTrue(self.source.exists())
        self.assertFalse(self.other.exists())
        self.assertFalse(scope.changed_guides("", head))
        self.assertFalse(scope.changed_guides(self.base, self.base))
        self.assertFalse(scope.changed_guides(head, head))

    def test_other_edits_additions_and_deletions_require_source_checks(self):
        self.source.write_text("changed")
        self.assertFalse(scope.changed_guides(self.base, self.commit()))
        before = self.git("rev-parse", "HEAD")
        new = self.guide.with_name("New.md")
        new.write_text("new")
        after = self.commit()
        self.assertFalse(scope.changed_guides(before, after))
        new.unlink()
        self.assertFalse(scope.changed_guides(after, self.commit()))

    def test_mode_change_and_rename_require_source_checks(self):
        self.git("add", str(self.guide))
        self.git("update-index", "--chmod=+x", str(self.guide))
        self.git("-c", "user.name=Example", "-c", "user.email=a@example.org",
                 "commit", "-qm", "mode")
        self.assertFalse(scope.changed_guides(self.base, self.git("rev-parse", "HEAD")))
        self.guide.rename(self.guide.with_name("Renamed.md"))
        self.assertFalse(scope.changed_guides(self.base, self.commit()))

    def test_reject_out_of_range_reversed_and_external_paths(self):
        for suffix in ("#L0", "#L1-L3", "#L2-L1", "#Lx"):
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                self.guide.write_text(f"[Step](../../Edition/P/Example.lean{suffix})")
                scope.check_links([self.guide])
        self.guide.write_text("[Step](../../../Elsewhere.lean)")
        with self.assertRaises(ValueError):
            scope.check_links([self.guide])
