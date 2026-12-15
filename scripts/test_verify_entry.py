from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify_entry


class TargetTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        replacement = patch.object(verify_entry, "ROOT", self.root)
        replacement.start()
        self.addCleanup(replacement.stop)
        self.target = verify_entry.Target("project-01", "SomeResultB", "Source.part",
                                          "Reading.part", "SomeResult.Second")

    def test_wrong_part(self):
        self.target.path.parent.mkdir(parents=True)
        self.target.path.write_text("Source · project-01 · Statements.SomeResultProvedA · lines 1–4\n")
        with self.assertRaisesRegex(ValueError, "Wrong proof wrapper"):
            self.target.source()

    def test_wrong_statement(self):
        self.target.path.parent.mkdir(parents=True)
        target = verify_entry.Target("project-01", "OtherB", "Source.part", "Reading.part",
                                     "SomeResult.Second")
        target.path.write_text("Source · project-01 · Statements.OtherProvedB · lines 1–4\n")
        with self.assertRaisesRegex(ValueError, "Wrong statement"):
            target.source()

    def test_public_statement_must_be_unchanged(self):
        path = self.root / "SomeResult.lean"
        path.write_text("def Second := True\n")
        hashes = {("project-01", "Statements.SomeResult"): sha256(path.read_bytes()).hexdigest()}
        library = SimpleNamespace(lookup=lambda *_: SimpleNamespace(path=path), hashes=hashes)
        verify_entry.check_statement(self.target, library)
        path.write_text("def Second := False\n")
        with self.assertRaisesRegex(ValueError, "differs from the archive"):
            verify_entry.check_statement(self.target, library)
