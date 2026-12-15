import Notes.UnitDerivatives.Proof
import Lean

open ArithmeticCore.V.LogJacobianBounds UnitDerivatives

example : (type_of% @localBound) = (type_of% @local_log_derivative_bound) := rfl

-- With two generators the derivative bound is just the larger of two values.
example {K : Type} [Field K] [CharZero K] (v : Valuation K Value)
    (B : Subalgebra ℚ K) (d : Derivation ℚ K K) (a b : K)
    (small : ∀ x ∈ B, v x ≤ 1) (gen : Algebra.adjoin ℚ {a, b} = B)
    (x : K) (hx : x ∈ B) : v (d x) ≤ max (v (d a)) (v (d b)) := by
  classical
  have h := generatorBound v B d small {a,b} (by simpa using gen) x hx
  simpa [Finset.sup_insert] using h

-- Discreteness matters. On rational exponents, all values below 2
-- have a larger value below 2 even though the set is bounded.
example : BddAbove (Set.Ioo (0 : ℚ) 2) ∧
    ∀ q ∈ Set.Ioo (0 : ℚ) 2, ∃ r ∈ Set.Ioo (0 : ℚ) 2, q < r := by
  refine ⟨⟨2, fun q hq => hq.2.le⟩, ?_⟩
  rintro q ⟨pos, small⟩
  exact ⟨(q + 2) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``boundedAscent, ``localBound, ``generatorBound, ``ofFiniteGeneration,
      ``local_log_derivative_bound] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``boundedAscent, [``Int.exists_greatest_of_bdd]),
      (``localBound, [``boundedAscent, ``log_deriv_le_max_unit_derivs,
        ``exists_unit_with_larger_deriv]),
      (``ofFiniteGeneration, [``localBound, ``generatorBound])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains ``local_log_derivative_bound then
      throwError "{name} uses the original conclusion"
