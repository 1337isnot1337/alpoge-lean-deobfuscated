import Notes.CubicRadical.Proof
import P.NumberFields.B.BinaryCubicRadicalComparison
import Lean

open NumberField MvPolynomial ArithmeticCore.NumberFields

namespace CubicRadical

variable {F : Type} [Field F] [NumberField F]

-- Project 01 · P.M31345 · lines 27–72 · adapted
/-- Equality of the two finsum expressions, by equality of their indexing predicates. -/
theorem radical_eq (a b : 𝓞 F) (hb : b ≠ 0) :
    binaryFormRadical 3 (X 0 * X 1 * (X 0 - X 1)) a b =
      StatementData.logarithmicRadical2 ((a : F) / b) := by
  have eval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  unfold binaryFormRadical StatementData.logarithmicRadical2
  simp_rw [eval, detects_iff _ a b hb]

/-- Scaling both coordinates by the same nonzero algebraic integer has no effect. -/
theorem scale (a b c : 𝓞 F) (hb : b ≠ 0) (hc : c ≠ 0) :
    binaryFormRadical 3 (X 0 * X 1 * (X 0 - X 1)) (c * a) (c * b) =
      binaryFormRadical 3 (X 0 * X 1 * (X 0 - X 1)) a b := by
  rw [radical_eq _ _ (mul_ne_zero hc hb), radical_eq _ _ hb]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hc)]

theorem comparison : type_of% @cubic_radical_le_log_radical := by
  intro K _ _ a b _ hb _
  exact (radical_eq a b hb).le

/-- At 2 the difference has extra divisibility. At 7 all three orders agree. -/
theorem orders :
    (padicValInt 2 42, padicValInt 2 70, padicValInt 2 (42 - 70)) = (1, 1, 2) ∧
    (padicValInt 7 42, padicValInt 7 70, padicValInt 7 (42 - 70)) = (1, 1, 1) := by
  have byPowers {p n : ℕ} {z : ℤ} (hp : p ≠ 1) (hz : z ≠ 0)
      (lo : (p : ℤ) ^ n ∣ z) (hi : ¬ (p : ℤ) ^ (n + 1) ∣ z) : padicValInt p z = n := by
    rw [padicValInt_dvd_iff_of_ne_one hp, or_iff_right hz] at lo hi
    omega
  simp only [Prod.mk.injEq]
  repeat' constructor
  all_goals apply byPowers <;> decide

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := ``cubic_radical_le_log_radical
  for name in [source, ``shortFactor, ``product_lt_cube_iff, ``quotient_iff, ``detects_iff,
      ``finitePrimes, ``radical_eq, ``scale, ``comparison, ``orders] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, step) in [(``comparison, ``radical_eq), (``scale, ``radical_eq),
      (``radical_eq, ``detects_iff), (``finitePrimes, ``detects_iff), (``detects_iff, ``quotient_iff),
      (``quotient_iff, ``product_lt_cube_iff), (``product_lt_cube_iff, ``shortFactor)] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    unless deps.contains step do throwError "Missing {step} in {name}"
    if deps.contains source then throwError "{name} uses the source theorem"

end CubicRadical
