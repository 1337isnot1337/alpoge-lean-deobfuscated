import Notes.PowerSumRoots.Proof
import P.Arithmetic.R.RootBoundsFromPowerSums
import Lean

open Finset ArithmeticCore.FrobeniusProjectiveFiltration PowerSumRoots

-- `type_of%` below states each result with exactly the type of the source theorem.
theorem card_le_source_constant (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n := by
  have square : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  exact square.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))

-- The original relative bound. Its assumption that `z a₀` is the largest root is unused.
theorem sourceRelative : type_of% @max_root_le_of_relative_power_sums := by
  intro ι _ z a₀ _ δ sums
  have nonneg : 0 ≤ δ :=
    (norm_nonneg _).trans (by simpa using sums 0 (Fintype.card_pos_iff.mpr ⟨a₀⟩))
  exact (relative_bound z a₀ sums).trans
    (mul_le_mul_of_nonneg_right (card_le_source_constant _) nonneg)

-- The original common bound.
theorem sourceCommon : type_of% @root_norm_le_of_power_sums := by
  intro ι _ z A sums a
  have nonneg : 0 ≤ A := (norm_nonneg _).trans (sums 0 (Fintype.card_pos_iff.mpr ⟨a⟩))
  exact (common_bound z a sums).trans
    (max_le_max_left 1 (mul_le_mul_of_nonneg_right (card_le_source_constant _) nonneg))

-- The roots 2, -1, -1 have power sums 0, 6, 6 and satisfy the hypotheses with δ = 3.
def roots : Fin 3 → ℂ := ![2, -1, -1]

example : ∑ a, roots a ^ 1 = 0 ∧ ∑ a, roots a ^ 2 = 6 ∧ ∑ a, roots a ^ 3 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [roots, Fin.sum_univ_three]

example : ∀ j < Fintype.card (Fin 3), ‖∑ a, roots a ^ (j + 1)‖ ≤ 3 * ‖roots 0‖ ^ j := by
  intro j hj
  have hj : j < 3 := by simpa using hj
  interval_cases j <;> norm_num [roots, Fin.sum_univ_three]

-- The three bounds for this example.
example : (3 : ℝ) * 3 = 9 ∧ (3 : ℝ) ^ 2 * 2 ^ 3 * 3 = 216 ∧ (10 : ℝ) ^ 2 * 2 ^ 10 = 102400 := by
  norm_num

-- The last power sum is needed. Without it the roots R and -R pass every test for n = 2.
example (R : ℝ) (hR : 0 ≤ R) : let z : Fin 2 → ℂ := ![R, -R]
    ‖∑ a, z a ^ 1‖ = 0 ∧ ‖z 0‖ = R := by
  simp [abs_of_nonneg hR]

-- One root, where the relative bound is an equality.
example (w : ℂ) : ‖w‖ ≤ 1 * ‖w‖ := by
  simpa only [Fintype.card_fin, Nat.cast_one] using
    relative_bound (fun _ : Fin 1 => w) 0 (δ := ‖w‖) (by simp)

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let original := [``max_root_le_of_relative_power_sums, ``root_norm_le_of_power_sums,
    ``norm_coeff_prod_X_sub_C_le]
  for name in [``coefficient_le, ``leading_le, ``relative_bound, ``geometric_gap,
      ``geometric_bound, ``common_bound, ``uniform_bound, ``sourceRelative, ``sourceCommon] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for source in original do
      if value.getUsedConstants.contains source then
        throwError "{name} uses the original bound {source}"
  for (name, steps) in [
      (``coefficient_le, [``newton_identity_prod_linear_factors]),
      (``relative_bound, [``coefficient_le, ``leading_le]),
      (``geometric_bound, [``coefficient_le, ``leading_le, ``geometric_gap]),
      (``uniform_bound, [``geometric_bound])] do
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for step in steps do
      unless value.getUsedConstants.contains step do throwError "Missing step {step} in {name}"
