import Notes.NearestRootOfUnity.Proof
import P.Analytic.V.ValuationAndRootsOfUnityApproximation
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Lean

open Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction NearestRootOfUnity

example : (type_of% @NearestRootOfUnity.source) = (type_of% @exists_root_of_unity_near) := rfl

-- 7² is 1 modulo 2⁴. The nearest square root of 1 is -1, and it agrees modulo 2³ only.
example : (2 : ℤ) ^ 4 ∣ 7 ^ 2 - 1 ∧ (2 : ℤ) ^ 3 ∣ 7 - (-1) ∧ ¬ (2 : ℤ) ^ 4 ∣ 7 - (-1) ∧
    (2 : ℤ) ∣ 7 - 1 ∧ ¬ (2 : ℤ) ^ 2 ∣ 7 - 1 := by decide

-- The same loss of one power of 2 occurs at every precision from 2³ on.
theorem loss_is_sharp (k : ℕ) : let x : ℤ := 2 ^ (k + 2) - 1
    (2 : ℤ) ^ (k + 3) ∣ x ^ 2 - 1 ∧ ¬ (2 : ℤ) ^ (k + 3) ∣ x - 1 ∧ ¬ (2 : ℤ) ^ (k + 3) ∣ x + 1 := by
  have positive : (0 : ℤ) < 2 ^ k := by positivity
  refine ⟨⟨2 ^ (k + 1) - 1, by ring⟩, fun h => ?_, fun h => ?_⟩
  · have := Int.le_of_dvd (by rw [pow_add]; linarith) h
    rw [pow_add, pow_add] at this
    linarith
  · have := Int.le_of_dvd (by rw [pow_add]; linarith) h
    rw [pow_add, pow_add] at this
    linarith

-- The distances from 1 to i, -1 and -i multiply to 4, which is -(1 + i)⁴.
example : let i : GaussianInt := ⟨0, 1⟩
    (1 - i) * (1 - i ^ 2) * (1 - i ^ 3) = 4 ∧ (4 : GaussianInt) = -(1 + i) ^ 4 ∧
    1 - i = -i * (1 + i) ∧ 1 - i ^ 2 = -i * (1 + i) ^ 2 ∧ 1 - i ^ 3 = 1 + i := by decide

-- Without all the roots of unity the conclusion fails. The only integer cube root of 1
-- is 1, and 2³ is 1 modulo 7.
example : (7 : ℤ) ∣ 2 ^ 3 - 1 ∧ ∀ y : ℤ, y ^ 3 = 1 → ¬ (7 : ℤ) ∣ 2 - y := by
  refine ⟨by decide, fun y hy => ?_⟩
  rcases (pow_eq_one_iff_of_ne_zero three_ne_zero).1 hy with rfl | ⟨_, even⟩
  · decide
  · exact absurd even (by decide)

-- If n is a unit at v, the nearest root is as close to x as xⁿ is to 1.
example {R Γ : Type*} [CommRing R] [IsDomain R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {n : ℕ} (hn : 0 < n) {z : R} (hz : IsPrimitiveRoot z n)
    (unit : v (n : R) = 1) (x : R) : ∃ j < n, v (x - z ^ j) ≤ v (x ^ n - 1) := by
  simpa [unit] using nearest_rootOfUnity v hn hz x

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``nearest, ``nearest_rootOfUnity, ``NearestRootOfUnity.source, ``loss_is_sharp,
      ``exists_root_of_unity_near] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``nearest, [``Finset.exists_min_image]),
      (``nearest_rootOfUnity, [``nearest, ``prod_sub_pow_primitiveRoot_identities]),
      (``NearestRootOfUnity.source, [``nearest_rootOfUnity])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains ``exists_root_of_unity_near then
      throwError "{name} uses the original conclusion"
