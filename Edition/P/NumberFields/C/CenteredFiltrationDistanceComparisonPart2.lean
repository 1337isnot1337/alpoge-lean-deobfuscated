/- Reading edition
Shows that centering commutes with filtration addition and bounds the squared distance
between centered filtrations using their image distance and two Busemann pairing errors.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Arithmetic.B.BusemannLowerBoundForBoxSums
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.G.GeodesicConvexityAndRigidity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace BusemannDistance
theorem centered_box_add {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : (u ⊞₂ w).centerByFirstMoment = u.centerByFirstMoment ⊞₂ w.centerByFirstMoment := by
  symm
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

theorem sq_sub_le_of_mul_bound {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏)
theorem dist_sq_le_of_busemann_bounds {x x' : Filtration2 𝔏} {c : ℝ} (h : v.b x' (v.centeredLift x) - pairing2 x.centerByFirstMoment x'.centerByFirstMoment ≤ c)
    (h' : v.b x (v.centeredLift x') - pairing2 x'.centerByFirstMoment x.centerByFirstMoment ≤ c) :
    dist x.centerByFirstMoment x'.centerByFirstMoment ^ 2 - 6 * c - 4 * (norm2 x.centerByFirstMoment * √c) ≤ dist (v.centeredLift x) (v.centeredLift x') ^ 2 := by
  have short : ∀ y z, dist (v.centeredLift y) (v.centeredLift z) ≤ dist y.centerByFirstMoment z.centerByFirstMoment := fun y z => (v.centeredLift_bounds y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').centerByFirstMoment = x.centerByFirstMoment ⊞₂ (2 : ℝ≥0) • x'.centerByFirstMoment := by rw [centered_box_add, Filtration2.centerByFirstMoment_smul]
  have hGramIneq : pairing2 x.centerByFirstMoment x'.centerByFirstMoment + 2 * norm2 x'.centerByFirstMoment ^ 2 ≤ pairing2 x'.centerByFirstMoment (x.centerByFirstMoment ⊞₂ (2 : ℝ≥0) • x'.centerByFirstMoment) := by
    have := inner_add_le_inner_box x'.centerByFirstMoment x.centerByFirstMoment ((2 : ℝ≥0) • x'.centerByFirstMoment)
    rwa [inner_smul_right2, inner_self, inner_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.centeredLift (x ⊞₂ x')) (v.centeredLift x) ≤ norm2 x'.centerByFirstMoment := E.IsAdmissibleZeta.dist_nu_add_le_norm_centered v x x'
  have d₁₂ : dist (v.centeredLift (x ⊞₂ x')) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm2 x'.centerByFirstMoment := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.centerByFirstMoment = x'.centerByFirstMoment ⊞₂ x'.centerByFirstMoment := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_box_smul_same 1 1 x'.centerByFirstMoment).symm
    rw [two, centered_box_add, e]
    simpa only [dist_self, zero_add, dist_self_box] using dist_box_le_add_dist x.centerByFirstMoment x'.centerByFirstMoment x.centerByFirstMoment (x'.centerByFirstMoment ⊞₂ x'.centerByFirstMoment)
  have hNormSqLower : norm2 x'.centerByFirstMoment ^ 2 - 2 * (c / 2) ≤ (dist (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x' (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.inner_le_busemann x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have controlled_approx_of_same_point : dist (v.centeredLift (x ⊞₂ x')) (mid (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have hNormSqLowerX : norm2 x.centerByFirstMoment ^ 2 - 2 * (c + norm2 x.centerByFirstMoment * √c) ≤
      dist (v.centeredLift x') (mid (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x (v.centeredLift x') (v.centeredLift (x ⊞₂ x')))).1
    have low := (v.inner_le_busemann x (x ⊞₂ x')).1
    have sup := inner_add_le_inner_box x.centerByFirstMoment x.centerByFirstMoment x'.centerByFirstMoment
    have hDistMulLe := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.centeredLift x') (v.centeredLift (x ⊞₂ x')) _).trans
      (add_le_add le_rfl controlled_approx_of_same_point)) (normOf_nonneg x.centerByFirstMoment)
    rw [centered_box_add] at low
    rw [inner_self] at sup
    rw [inner_comm] at h'
    linarith
  have side : dist (v.centeredLift x') (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ norm2 x.centerByFirstMoment ^ 2 + norm2 x'.centerByFirstMoment ^ 2 + 2 * pairing2 x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, NNReal.coe_ofNat]
    linarith
  have cn := dist_mid_sq_le (v.centeredLift x) (v.centeredLift (x ⊞₂ (2 : ℝ≥0) • x')) (v.centeredLift x')
  rw [dist_sq_eq_norm_sq_sub_inner, dist_comm]
  linarith
end BusemannDistance

theorem busemann_dist_estimate : CenteredDistanceComparisonReduction := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.inner_le_busemann x x').1) (inner_comm x.centerByFirstMoment x'.centerByFirstMoment ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).centerByFirstMoment = mid x.centerByFirstMoment x'.centerByFirstMoment := by
    rw [Filtration2.centerByFirstMoment_smul, BusemannDistance.centered_box_add, mid_eq_half_smul_box, one_div]
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.centeredLift x) ≤ 1 / 2 * dist x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (v.centeredLift_bounds _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_left_geodesic _ _ hHalfMem]
  have d₂ : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.centeredLift x') ≤ (1 - 1 / 2) * dist x.centerByFirstMoment x'.centerByFirstMoment := by
    refine (v.centeredLift_bounds _ _).1.trans_eq ?_
    rw [mean, mid, dist_geodesic_right _ _ hHalfMem]
  have controlled_approx_of_same_point : dist (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.centeredLift x) (v.centeredLift x')) ≤ √(2 * c + norm2 x.centerByFirstMoment * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := BusemannDistance.dist_sq_le_of_busemann_bounds v h h'
    linarith
  have hPairBound := v.geodesicConcave_busemann T (v.centeredLift x) (v.centeredLift x') _ hHalfMem
  have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v T (v.centeredLift ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.centeredLift x) (v.centeredLift x')))).1
  have := mul_le_mul_of_nonneg_left controlled_approx_of_same_point (normOf_nonneg T.centerByFirstMoment)
  rw [mid] at distBound2 this
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates
