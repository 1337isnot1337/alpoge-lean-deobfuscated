from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import edition_builds as builds


class BuildRecordsTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name)
        for path in builds.CONFIG:
            (root / path).write_text(path)
        replacement = patch.object(builds, "ROOT", root)
        replacement.start()
        self.addCleanup(replacement.stop)
        modules = {}
        for name in ("A", "B", "C", "D"):
            path = root / (name + ".lean")
            path.write_text(name)
            modules[name] = SimpleNamespace(path=path, projects=("p",), original=name, reading=name)
        self.library = SimpleNamespace(by_name=modules, lookup=lambda project, name: modules[name])
        self.graph = {("p", "A"): (), ("p", "B"): (("p", "A"),),
                      ("p", "C"): (("p", "B"),), ("p", "D"): ()}
        self.records = builds.fingerprints(self.library, self.graph, ["C", "D"])

    def test_changed_dependency_invalidates_only_its_importers(self):
        self.assertEqual(set(self.records), {"A", "B", "C", "D"})
        self.library.by_name["A"].path.write_text("changed")
        self.assertEqual(set(builds.current(self.library, self.graph, self.records)), {"D"})

    def test_missing_record_cannot_certify_an_importer(self):
        self.records.pop("B")
        self.assertEqual(set(builds.current(self.library, self.graph, self.records)), {"A", "D"})

    def test_changed_dependency_pin_invalidates_all(self):
        (builds.ROOT / "lake-manifest.json").write_text("new revision")
        self.assertFalse(builds.current(self.library, self.graph, self.records))
