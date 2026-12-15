"""Guard the isolation of private names when replaying multiple Lean modules."""
import unittest

from check_local_lifts import projection_bound_source


class ProjectionBoundSourceTest(unittest.TestCase):
    def setUp(self):
        self.lines = [""] * 266
        self.lines[90] = "private theorem w843908 (T : Finset ι) (t : v973332 dep → ℕ) :"
        self.lines[265] = "      rw [hat, w843908]"

    def test_only_renames_the_private_helper_and_its_use(self):
        self.lines[100] = "theorem w843908_other : True := trivial"
        result = projection_bound_source("\n".join(self.lines)).splitlines()
        self.assertEqual(result[90], self.lines[90].replace("w843908", "w843908_projection"))
        self.assertEqual(result[265], "      rw [hat, w843908_projection]")
        self.assertEqual(result[100], self.lines[100])

    def test_rejects_an_unexpected_use(self):
        self.lines[100] = "  exact w843908 T t"
        with self.assertRaisesRegex(ValueError, "P.M79791"):
            projection_bound_source("\n".join(self.lines))

    def test_rejects_a_public_helper(self):
        self.lines[90] = self.lines[90].removeprefix("private ")
        with self.assertRaisesRegex(ValueError, "P.M79791"):
            projection_bound_source("\n".join(self.lines))
