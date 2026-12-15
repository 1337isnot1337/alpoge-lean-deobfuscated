import Notes.HeightRecursion.Proof
import Notes.HeightRecursion.Degree
import P.NumberFields.H.HeightRecursionDiscriminantEstimate
import Lean

open NumberField Module ArithmeticCore.NumberFields

namespace HeightRecursion

-- Project 06 · P.M77537 · lines 6–43 · adapted
theorem source_degree : type_of% @degree_le_twice_one_add_log_discr := by
  intro F _ _
  have h := degree_sum F
  have hL := log_discr_nonneg F
  have hd : 0 < finrank ℚ F := finrank_pos
  have hq : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by positivity
  linarith

-- Project 06 · P.M52806 · lines 13–47 · adapted
/-- The coefficient of 1 + log |disc F| can be taken to be 2 B B!. -/
theorem parameter (B : ℕ) (F : Type) [Field F] [NumberField F] :
    parameterBound4 B F ≤ (2 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  refine (height_bound B hd (log_discr_nonneg F) (degree_sum F)).trans ?_
  push_cast
  have h : 1 + 2 * Real.log |(discr F : ℝ)| ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    linarith
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (B : ℝ) * B.factorial)).trans_eq (by ring)

theorem source_height : type_of% @height_recursion_discriminant_bound := by
  intro B F _ _
  refine (parameter B F).trans ?_
  have hL := log_discr_nonneg F
  gcongr
  norm_num

-- Project 06 · P.M57941 · lines 48–53 · adapted
/-- The radical estimate remains an input, with no assumption on how B was found. -/
theorem conductor {B : ℕ → ℕ} (hB : heightRadicalBoundFamily B) :
    uniformHeightConductorFamily fun n => 2 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  exact (hB n F x h0 h1).trans (add_le_add_right (parameter (B n) F) _)

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let originals := [``height_recursion_discriminant_bound, ``degree_le_twice_one_add_log_discr,
    ``conductor_family_of_height_radical]
  let steps := [(``source_height, [``parameter]), (``conductor, [``parameter]),
    (``parameter, [``height_bound, ``degree_sum]), (``source_degree, [``degree_sum]),
    (``degree_sum, [``discr_lower]), (``height_bound, [``log_power]),
    (``log_power, [``power_tangent, ``peak_bound]), (``peak_bound, [``power_tangent])]
  for name in originals ++ steps.map Prod.fst ++ [``power_tangent, ``discr_lower, ``log_discr_nonneg] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do throwError "Unexpected axioms in {name}: {axioms}"
  for (name, required) in steps do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in required do
      unless deps.contains step do throwError "Missing {step} in {name}"
    for orig in originals do
      if deps.contains orig then throwError "{name} uses {orig}"

end HeightRecursion
