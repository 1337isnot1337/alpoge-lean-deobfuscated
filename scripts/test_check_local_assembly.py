"""Guard the source comparison for the local estimate."""
import unittest

from check_local_assembly import check_arguments, comparable, declaration, restore


class AssemblyTest(unittest.TestCase):
    def test_reading_notes_and_next_command(self):
        excerpt = """section
private theorem bound (x : ℝ) :
    x ≤ x := by
  -- Project 11 · P.M00000 · lines 1–3
  -- Explain the last step.
  exact le_rfl

theorem other : True := trivial
"""
        self.assertEqual(declaration(excerpt, 2),
                         "theorem bound (x : ℝ) :\n    x ≤ x := by\n  exact le_rfl")

    def test_restore_whole_names(self):
        inverse = {"level": "w123456", "Cell": "v123456"}
        self.assertEqual(restore("Cell.level x (level y) level2 level_map", inverse),
                         "v123456.w123456 x (w123456 y) level2 level_map")

    def test_keep_proof_except_for_adaptations(self):
        old = "theorem w123456 (x : ℕ) : x ≤ x := by\n  exact le_rfl"
        new = old.replace("exact le_rfl", "simp")
        self.assertNotEqual(comparable(old, False), comparable(new, False))
        self.assertEqual(comparable(old, True), comparable(new, True))
        self.assertNotEqual(comparable(old, True), comparable(new.replace("ℕ", "ℤ"), True))
        self.assertNotEqual(comparable(old, True), comparable(new.replace("≤", "<"), True))

    def test_require_explicit_boundary(self):
        with self.assertRaisesRegex(SystemExit, "proof boundary"):
            comparable("theorem tail : True := by_contra h", True)

    def test_constructor_arguments(self):
        args = [f"w{i:06}" for i in range(24)]
        source = "@w810608 " + " ".join(args)
        reading = "@assemble " + " ".join(args)
        check_arguments(source, reading, {"assemble": "w810608"})
        args[5], args[6] = args[6], args[5]
        with self.assertRaisesRegex(SystemExit, "constructor arguments"):
            check_arguments(source, "@assemble " + " ".join(args), {"assemble": "w810608"})

    def test_detect_missing_application_or_short_list(self):
        for text in ["other", "@w810608 x y z"]:
            with self.subTest(text=text), self.assertRaisesRegex(SystemExit, "constructor arguments"):
                check_arguments(text, text, {})
