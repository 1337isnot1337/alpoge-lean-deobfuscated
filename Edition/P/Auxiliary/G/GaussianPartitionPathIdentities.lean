/- Reading edition
Relates Gaussian joint laws of comparable partition paths to quantile distances and inner
products, deriving a Gaussian hinge formula for integrated column dimension.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportH
public import P.AdditionalResults.S.SingleModuleReexportA
public import P.Auxiliary.G.GaussianPairQuadrantMeasures
import P.Auxiliary.G.GaussianPairContinuityAndCovariance
import P.Auxiliary.G.GaussianHingeIdentification
import P.Auxiliary.C.ConvexPositivePartRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.TransportEntropy
open MetricCone
universe u

theorem gaussianPair_map_fst (p q r : ℝ) : (gaussianPair p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [gaussianPair, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem pair_integral_eq_hinge_integral {K : Type} [Field K] {M : FiniteRankModel.{u} K} (hm : M.mass2 = 1) (y : M.F) {y' : M.F}
    (h0 : y'.mean2 = 0) (ϑ : ℝ) :
    integratedStepDimension (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure y y' := by
  have snd := Filtration2.integrable_snd y y'
  have hSndAddIntegrable : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Filtration2.jointMeasure y y') := snd.add (integrable_const ϑ)
  have symmetricTowerExcess : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Filtration2.jointMeasure y y') :=
    PositivePartMoments.integrable_pos_part_sub ((Filtration2.integrable_fst y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [two_column_integral_eq_integral_max hm, split]
  rw [integral_add hSndAddIntegrable symmetricTowerExcess, integral_add snd (integrable_const ϑ), ← Filtration2.degree_eq_integral_snd, h0, integral_const,
    Filtration2.jointMeasure_univ, FiniteRankModel.lattice_unitDim_eq, hm, one_smul, zero_add]

variable {N : Type} [SizedIndex N] [DecidableEq N] {K : Type} [Field K] {M : FiniteRankModel.{u} K} {Q : PartitionPath N → Prop}
  {F : PartitionPath N → M.F} (h : GaussianStepIntersections Q F) {I : Finset N} {x x' : PartitionPath N}
include h

theorem exists_gaussianPair_quantile_dist (hx : Q x) (hx' : Q x') (hc : PartitionPath.Comparable3 I x x') :
    ∃ q r, Filtration2.jointMeasure (F x) (F x') = gaussianPair x.norm q r ∧ PartitionPath.quantileDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := PartitionPath.pairing_sq_le_mul_self hc.1 hc.2.1
  rw [← hc.1.norm_sq_eq_pairing, ← hc.2.1.norm_sq_eq_pairing] at cs
  obtain ⟨-, h₂, h₃⟩ := BinaryToPair.gram_factorization_of_sq_le_mul (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.norm_nonneg2] at h₂ h₃
  refine ⟨_, _, Filtration2.jointMeasure_unique _ _ fun a b => (gaussianPair_quadrant _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_sq_eq_pairing h₂ (h₃.trans hc.2.1.norm_sq_eq_pairing) a b).symm, ?_⟩
  rw [PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1, ← hc.1.norm_sq_eq_pairing, ← hc.2.1.norm_sq_eq_pairing]
  linear_combination 2 * h₂ - h₃

theorem dist_eq2 (hx : Q x) (hx' : Q x') (hc : PartitionPath.Comparable3 I x x') :
    dist (F x) (F x') = PartitionPath.quantileDist I x x' := by
  obtain ⟨q, r, law, sq⟩ := exists_gaussianPair_quantile_dist h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [Filtration2.dist_sq_eq_integral_shiftOverlap, law, integral_sq_sub_gaussianPair, ← sq, PartitionPath.quantileDist]

theorem law_eq_gaussian (hx : Q x) (hI : x.Adapted2 I) : (F x).extendedGroupLaw = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.compatible_scales one_pos one_pos
  rw [PartitionPath.scale_one] at self
  obtain ⟨q, r, law, -⟩ := exists_gaussianPair_quantile_dist h hx hx self
  rw [Filtration2.extendedGroupLaw, law, gaussianPair_map_fst]

theorem state_comparison_of_same_subset (hx : Q x) (hI : x.Adapted2 I) : (F x).mean2 = 0 := by
  rw [Filtration2.mean2, law_eq_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem norm_eq2 (hx : Q x) (hI : x.Adapted2 I) : norm2 (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (normOf_nonneg _) x.norm_nonneg2).1 ?_
  rw [Filtration2.norm_sq_eq_integral_sq, law_eq_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem val_step_embed (hx : Q x) (hI : x.Adapted2 I) (b : ℝ) : FiniteRankModel.size2 ((F x).step b) = scaledGaussianTail x.norm b := by
  rw [← FiniteRankModel.val_eq_dim, ← Filtration2.distribution_Ici, law_eq_gaussian h hx hI, GaussianLimits.gaussian_map_Ici_eq]

theorem embed_base_eq_zero (h₀ : Q PartitionPath.topPath) : F PartitionPath.topPath = 0 :=
  normOf_eq_zero.1 ((norm_eq2 h h₀ (PartitionPath.supported_zero (I := ∅))).trans PartitionPath.norm_zero2)

theorem inner_eq_integral_mul (hx : Q x) (hx' : Q x') (hc : PartitionPath.Comparable3 I x x') : pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' := by
  rw [pairing2, norm_eq2 h hx hc.1, norm_eq2 h hx' hc.2.1, dist_eq2 h hx hx' hc, PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1, hc.1.norm_sq_eq_pairing,
    hc.2.1.norm_sq_eq_pairing]
  ring

theorem scale_eq_smul (hQ : ChainClosure Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.scale_transfer_props ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.compatible_scales pos one_pos
  have pairwise_first_rows_independent := hI.dist_scale_scale2 pos one_pos
  rw [PartitionPath.scale_one] at chain pairwise_first_rows_independent
  refine GaussianLimits.eq_smul_of_norm_dist ?_ ?_
  · rw [norm_eq2 h (hQ.scale hx pos) (hI.scale_transfer_props pos), norm_eq2 h hx hI, (hQ.plus hx).norm_scale pos]
  · rw [dist_eq2 h (hQ.scale hx pos) hx chain, pairwise_first_rows_independent, norm_eq2 h hx hI]

theorem integratedColumnDimension_pair (hm : M.mass2 = 1) (hx : Q x) (hx' : Q x') (hc : PartitionPath.Comparable3 I x x') (ϑ : ℝ) :
    integratedColumnDimension F (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := exists_gaussianPair_quantile_dist h hx hx' hc
  rw [← integral_hinge_gaussianPair sq, ← law, ← pair_integral_eq_hinge_integral hm _ (state_comparison_of_same_subset h hx' hc.2.1), integrated_column_dimension_eq_integral]
  simp only [Scheme2.pair2, apply_ite F]

theorem map_box_of_quantile_inner_add {w y z : PartitionPath N} (hw : Q w) (hy : Q y) (hz : Q z) (copyTailWeight : PartitionPath.Comparable3 I w y)
    (wz : PartitionPath.Comparable3 I w z) (yz : PartitionPath.Comparable3 I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.Adapted2 I → PartitionPath.quantileInner I w u = ϱ * PartitionPath.quantileInner I z u + PartitionPath.quantileInner I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w copyTailWeight.1
  have hScale8 := add y copyTailWeight.2.1
  have hSplit5 := add z wz.2.1
  rw [PartitionPath.pairing_comm I z w, PartitionPath.pairing_comm I y w] at ww
  rw [PartitionPath.pairing_comm I y z] at hSplit5
  have box : norm2 ((ϱ • F z) ⊞₂ F y) ^ 2 = PartitionPath.quantileInner I w w := by
    rw [normOf_box_sq, normOf_smul, mul_pow, inner_smul_left2, norm_eq2 h hz yz.2.1, norm_eq2 h hy yz.1, inner_eq_integral_mul h hz hy yz.symm,
      yz.1.norm_sq_eq_pairing, yz.2.1.norm_sq_eq_pairing, ww, hScale8, hSplit5]
    ring
  refine box_of_box (le_of_eq ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ?_)) (le_of_eq ?_)
  · rw [box, norm_eq2 h hw copyTailWeight.1, copyTailWeight.1.norm_sq_eq_pairing]
  · rw [box, inner_smul_right2, inner_eq_integral_mul h hw hz wz, inner_eq_integral_mul h hw hy copyTailWeight, ww]

end AuxiliaryTheory.TransportEntropy
