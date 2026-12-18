/- Reading edition
Use the interval model and the numerical window bounds to construct tower
constants. Define level realization by lifting ordered levels to a common depth.
-/

import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.PrimeCoordinates.G.GaussianRowMixingAndInterpolationError

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels MetricCone PrimeCoordinates

private def ofSharedIntervalData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    {n : ℕ} {η l : ℝ}
    (T : IntervalDimensionModel D n η l) (h : PrimeCoordinates.WindowParams p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  generator_zero_level E _ := T.generator_zero_level E
  G_equivariant := T.G_equivariant
  G_box_add_eq j hj := T.generator_mono j j le_rfl hj
  G_neg_eq j hj E hE := by simpa using T.generator_unit_invariant j hj (-1) E hE
  G_eq_of_congr j hj E E' _ _ := T.G_eq_of_congr j hj E E'
  G_le_partition := T.generator_le_partition
  G_norm_sq_and_gaussian_moments j hj E hE := ⟨(T.gram_partition_generator j hj E hE).2, WeightedStepFiberCompatibility.hasGaussianMoments_growth_level T (by linarith [h.seven_le_p]) hj hE⟩
  equivariant_polar_family_of_weights j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _ hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_family_le_of_le j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _ hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  growth_geodesic_moments_and_bounds _ hj _ hα _ hE := WeightedStepFiberCompatibility.growth_geodesic_moments_and_bounds T hj h hα hE
  q_equivariant := T.q_equivariant
  q_le_scaled_partition := T.q_le_scaled_partition
  q_norm_le := T.q_norm_le
  f_equivariant := T.prepend_digit_symmetric
  f_le_partition := T.prepend_digit_le_partition
  f_norm_sq_eq := T.f_norm_sq_eq
  q_join_G_gaussian_moments j hj E₁ E₂ hE := (T.gaussian_moments_and_box j hj 1 le_rfl E₁ E₂ hE).2.2.2
  box_line_eq_of_sub_dvd_by_prime2 j hj _ _ _ _ hE hs := WeightedStepFiberCompatibility.PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (y := LevelFunction.mul (upperThreshold η l) (T.G j))
      (T.prime_shift_invariant j hj) hE hs
  three_sample_row_interpolation _ hj _ hr _ _ hE := WeightedStepFiberCompatibility.three_sample_row_interpolation T hj hE h.seven_le_p hr
  scaled_q_bounds j hj ρ hρ E hE := ⟨(T.scaled_q_approximation j hj ρ hρ).1.inFixedPolar E hE,
      (T.scaled_q_approximation j hj ρ hρ).2 E hE⟩
  stabilizerProj_eq_smul_f j hj ϱ hGammaLe10 E E' hE := by
    have line : PrimeCoordinates.linearCombo E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [PrimeCoordinates.linearCombo, Int.cast_natCast]
    exact line ▸ T.stabilizerProj_eq_smul_prepend_up2 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hGammaLe10) E E' hE
  row_interpolation_of_alpha_lower _ hj _ _ s _ _ _ hk hc hα hα₁ hE := WeightedStepFiberCompatibility.row_interpolation_of_alpha_lower T hj hE hk hc h hα hα₁ s
  q_row_interpolation_dist_le _ hj _ _ s _ _ hk hc hE := WeightedStepFiberCompatibility.q_row_interpolation_dist_le T hj hE hk hc s

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def hasLevelRealization {l : ℝ} (S : TowerTransport W n l η) : Prop :=
  ∃ (D : WeightedSupportSystem S.W) (L : OrderedLevels D η l), ∀ j, S.T.G j = (L.G j).up n

end ArithmeticCore.E.Admissible9
