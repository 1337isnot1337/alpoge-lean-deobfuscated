"""Run with python3 -m unittest discover -s scripts."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import edition


class RecoveryTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.enterContext(patch.object(edition, "EDITION", Path(folder.name)))
        self.source = b"public import P.M00011\nexample := by\n  exact w000123\n"
        self.module = edition.Module(("a", "b"), "P.M00012", "P.Step", ((3, 2, 4),),
                                     ((b"hLocal", b"w000123"),))
        self.module.path.parent.mkdir()
        self.draft = (b"/- Reading edition\nA local step.\n-/\n\n"
                      b"public import P.Base\nexample := by\n    exact hLocal\n")
        self.module.path.write_bytes(self.draft)
        base = edition.Module(("a", "b"), "P.M00011", "P.Base", ())
        self.lib = edition.Library.__new__(edition.Library)
        self.lib.hashes = {("a", "P.M00012"): sha256(self.source).hexdigest()}
        self.lib.inverse = {b"hLocal": b"w999999"}
        self.lib.by_name = {"P.Base": base}
        self.lib.by_source = {(p, base.original): base for p in base.projects}

    def test_local_override_and_alignment(self):
        self.assertEqual(self.lib.recover(self.module), self.source)

    def test_wrong_variant_even_when_import_spelling_matches(self):
        self.lib.by_source["b", "P.M00011"] = edition.Module(("b",), "P.M00011", "P.Other", ())
        with self.assertRaisesRegex(ValueError, "wrong version"):
            self.lib.recover(self.module)

    def test_changed_proof(self):
        self.module.path.write_bytes(self.draft.replace(b"exact", b"apply"))
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            self.lib.recover(self.module)

    def test_remaining_code(self):
        self.module.path.write_bytes(self.draft.replace(b"hLocal", b"w000123"))
        with self.assertRaisesRegex(ValueError, "Coded name"):
            self.lib.recover(self.module)

    def test_generated_identifiers_and_token_boundaries(self):
        inverse = {b"Parent": b"v000001", b"add_comm_step": b"w000002"}
        text = b"x.toParent add_comm_step_assoc hParent Parent' ParentX"
        recovered = b"x.tov000001 w000002_assoc hParent v000001' ParentX"
        self.assertEqual(edition.restore_names(text, inverse), recovered)
