"""Tests for the source-only parts of the SzpiroRationals check."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest
from unittest.mock import patch

import check_szpiro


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


if __name__ == "__main__":
    unittest.main()
