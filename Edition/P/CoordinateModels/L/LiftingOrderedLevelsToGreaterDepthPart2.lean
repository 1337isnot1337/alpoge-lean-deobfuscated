/- Reading edition
Shows that, for a dense ambient structure and an admissible window, an ordered level
family extends to a family at any depth n whose levels equal the original levels lifted
upward.
-/

module
public import P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2
import all P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2
import P.PrimeCoordinates.Z.ZilberPinkWindowLiftInterpolation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedStepFiberCompatibility
open MetricCone CompleteCATZeroSpace PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

open RowInterpolation in
theorem nonempty_interval_dimension_model [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : PrimeCoordinates.WindowParameterBounds p η l)
    (T : OrderedLevels D η l) (n : ℕ) :
    ∃ T' : IntervalDimensionModel D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq hProd5 using fun j => id (T.step j)
  have hGUp := fun {j} (hj : j ≤ n) => (hG j).up_properties h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (prependDigit (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (hGUp hj).1, fun _ hj _ _ => up_eq_of_pow_dvd_sub hj _,
    fun _ hj => (hGUp hj).2.2.2.1, fun _ _ => T.le_up_of_le h, fun _ hj => (hGUp hj).2.2.1,
    fun j hj _ hE => ⟨(hGUp hj).2.2.2.2.1 _ hE, (hG j).norm_sq_eq_weighted_step_sum h (nondegenerate_reduce hj hE)⟩,
    fun _ hj => (hGUp hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using lift_up_shift_add h (hG j) hj (hG' j) hL,
    fun j hj => symmetric_up2 hj ((hG j).prepend_digit_symmetric h),
    fun j hj => up_le_partition hj ((hG j).prepend_digit_symmetric h).eqv ((hG j).prepend_digit_le_partition h),
    fun j hj _ hE => ((hG j).prepend_digit_mass_and_norm_sq h (nondegenerate_reduce hj hE)).2, fun _ hj _ _ => up_eq_of_pow_dvd_sub hj _,
    fun j hj => le_up_of_le hj ((hG j).prepend_digit_flat h), fun j hj _ _ hL => by
      rw [← up_up j.le_succ hj (T.G j)]; exact up_prime_shift_invariant hj (fun _ _ => (hG j).prepend_box_up_shear_invariant h) hL,
    fun j hj => le_up_of_le hj ((hG' j).mono h (hG j) ((O j).lift_successor_one h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]),
    fun j hj => symmetric_up2 hj (hq j).symmetric2, fun _ hj _ _ => up_eq_of_pow_dvd_sub hj _,
    fun j hj β _ => up_unit_invariant hj (fun β _ => (hq j).scaleParameter h (hG j) β) β,
    fun j hj => le_up_of_le hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => up_le_smul_partition hj (hq j).symmetric2.eqv (hq j).le,
    fun j hj _ hE => norm_lift_le h (hG j) (hq j) hj.le (nondegenerate_reduce hj hE),
    fun j hj _ _ => lift_up_shift_add h (hG j) hj (hq j),
    fun j hj _ => mix_rows_admissible_and_bounds h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => gram_mix_rows h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => mix_rows_shift_add h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => gaussian_moments_and_box h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => endpoint_row_pair_estimate h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => lift_projected_row_approximation h (hG j) hj (hq j) hρ (hProd5 j ρ hρ),
    fun j hj _ _ hInput _ _ => stabilizerProj_eq_smul_prepend_up h (hG j) hj hInput,
    fun j hj _ hα C _ _ s => mix_rows_large_set_estimate h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => three_point_set_estimate h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end AuxiliaryTheory.CoordinateModels.WeightedStepFiberCompatibility
