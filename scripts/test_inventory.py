"""Small archives for the proof comparison reader."""
import hashlib
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import inventory


class VerifiedSourcesTest(unittest.TestCase):
    def setUp(self):
        tmp = self.enterContext(tempfile.TemporaryDirectory())
        self.root = Path(tmp)
        self.rows = []
        for name, modules in [("one.tar.gz", ["P.First", "P.Second"]), ("two.tar.gz", ["P.Last"])]:
            with tarfile.open(self.root / name, "w:gz") as tar:
                for module in modules:
                    source = f"-- {module}\n".encode()
                    row = dict(archive=name, project="abc", module=module,
                               sha256=hashlib.sha256(source).hexdigest())
                    self.rows.append(row)
                    info = tarfile.TarInfo(inventory.source_path(row))
                    info.size = len(source)
                    tar.addfile(info, io.BytesIO(source))

    def test_interleaved_requests_use_one_pass_per_archive(self):
        rows = [self.rows[i] for i in (0, 2, 1)]
        with patch.object(tarfile, "open", wraps=tarfile.open) as opened:
            result = {row["module"]: data for row, data in inventory.verified_sources(self.root, rows)}
            self.assertEqual(opened.call_count, 2)
        self.assertEqual(result, {"P.First": b"-- P.First\n", "P.Second": b"-- P.Second\n",
                                  "P.Last": b"-- P.Last\n"})

    def test_failures_identify_the_missing_or_changed_file(self):
        for key, value, message in [("module", "P.None", "Missing .*P/None.lean"),
                                    ("sha256", "invalid", "Checksum mismatch .*P/First.lean"),
                                    ("archive", "absent", "Download absent")]:
            with self.subTest(key=key), self.assertRaisesRegex(SystemExit, message):
                list(inventory.verified_sources(self.root, [{**self.rows[0], key: value}]))
