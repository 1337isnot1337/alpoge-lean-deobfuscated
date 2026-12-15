import Notes.ScaleThreshold.Uniform
import P.ExplicitBounds.E.ExponentialPowerBounds
import Lean

namespace ScaleThreshold

-- Project 11 · P.M65090 · w237565 · lines 12–22
theorem source_power : type_of% @ArithBounds.pow_le_exp_of_sq_le :=
  fun t K h => power t K ((exponent_le_square K).trans h)

-- Project 11 · P.M69332 · lines 19–29. Project 01 · P.M70776 · lines 72–77.
/-- Keep the original grouping of the exponent and recover all its numerical conclusions. -/
theorem source_bounds (M n : ℕ) (J : ℝ)
    (h : ((3 ^ (combined M n ^ 2 + 10 ^ 6 * (order M n + 1) ^ 3 + growth M n +
      11 * n + 20 + 10 ^ 30) : ℕ) : ℝ) ≤ J) : Bounds M n J := by
  apply bounds
  refine le_trans (Nat.cast_le.mpr ?_) h
  simpa only [remainder, Nat.add_assoc] using (improvement M n).le

example : cutoff 4 1 = 65536 ∧ 65536 < 3 ^ (4 ^ 2 + 1) := by
  norm_num [cutoff]

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let original := ``ArithBounds.pow_le_exp_of_sq_le
  let steps := [(``source_power, [``power, ``exponent_le_square]),
    (``power, [``half_exp]), (``exponent_le_square, [``half_exp]),
    (``above, [``power]), (``cutoff_lt, [``exponent_le_square]),
    (``bounds, [``above]), (``improvement, [``cutoff_lt]),
    (``source_bounds, [``improvement, ``bounds]), (``uniform, [``exponent_bounds]),
    (``uniform_bounds, [``uniform, ``bounds])]
  for name in original :: steps.map Prod.fst do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do throwError "Unexpected axioms in {name}: {axioms}"
  for (name, expected) in steps do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in expected do
      unless deps.contains step do throwError "Missing {step} in {name}"
    if deps.contains original then throwError "{name} uses the original estimate"

end ScaleThreshold
