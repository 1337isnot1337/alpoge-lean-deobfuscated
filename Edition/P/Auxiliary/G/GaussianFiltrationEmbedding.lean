/- Reading edition
Computes the laws of a filtration valued map on admissible partition paths as centered
Gaussians, deriving its first moment, norm, distances, inner products, scaling behavior,
and a linear decomposition via boxed sums.
-/

module

public import P.Analytic.S.SingleModuleReexportH
public import P.Analytic.S.SingleModuleReexportA
public import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences
import P.Auxiliary.G.GaussianPairMeasureContinuity
import P.Auxiliary.G.GaussianHingeIntegrals
import P.Auxiliary.C.ConvexPositivePartMomentRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.BoxCover
open MetricCone
universe u

theorem gaussianPair_map_fst (p q r : ℝ) :
    (gaussianPair p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [gaussianPair, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem pair_integral_eq_hinge_integral {K : Type} [Field K] {M : FiniteRankModel.{u} K} (hm : M.mass2 = 1) (y : M.F)
    {y' : M.F} (h0 : y'.mean2 = 0) (ϑ : ℝ) :
    integratedStepDimension (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (Filtration2.jointMeasure y y') :=
    (Filtration2.integrable_fst y y').sub (Filtration2.integrable_snd y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [two_column_integral_eq_integral_max hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((Filtration2.integrable_snd y y').add (integrable_const ϑ))
    (MeasureFacts.integrable_cutoff hX ϑ), integral_add (Filtration2.integrable_snd y y') (integrable_const ϑ),
    ← Filtration2.degree_eq_integral_snd y y', h0, integral_const, Filtration2.jointMeasure_univ, FiniteRankModel.lattice_unitDim_eq, hm]
  simp

variable {N : Type} [SizedIndex N] [DecidableEq N] {K : Type} [Field K] {M : FiniteRankModel.{u} K}
  {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : GaussianStepIntersections Q F) {I : Finset N} {x x' : PartitionPath N}
include h

theorem exists_gaussianPair_quantile_dist (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    ∃ q r, Filtration2.jointMeasure (F x) (F x') = gaussianPair x.norm q r ∧
      PartitionPath.quantileDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.norm_sq_eq_pairing
  obtain ⟨-, h2, h3⟩ := GramFactorization.gram_factorization_of_sq_le_mul (hA ▸ sq_nonneg _)
    (hc.2.1.norm_sq_eq_pairing ▸ sq_nonneg _) (PartitionPath.pairing_sq_le_mul_self hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (PartitionPath.norm_nonneg2 x)] at h2 h3
  refine ⟨_, _, Filtration2.jointMeasure_unique _ _ fun a b =>
    (gaussianPair_quadrant _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem dist_eq2 (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    dist (F x) (F x') = PartitionPath.quantileDist I x x' := by
  obtain ⟨q, r, hl, hd⟩ := exists_gaussianPair_quantile_dist h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ PartitionPath.quantileDist I x x' from Real.sqrt_nonneg _), Filtration2.dist_sq_eq_integral_shiftOverlap,
    hl, integral_sq_sub_gaussianPair, hd]

theorem extendedGroupLaw_eq_gaussian (hx : Q x) (hI : x.AdaptedTo I) :
    (F x).extendedGroupLaw = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.compatible_scales one_pos one_pos
  rw [PartitionPath.scale_one] at hc
  obtain ⟨q, r, hl, -⟩ := exists_gaussianPair_quantile_dist h hx hx hc
  rw [Filtration2.extendedGroupLaw, hl, gaussianPair_map_fst]

theorem state_comparison_of_same_subset (hx : Q x) (hI : x.AdaptedTo I) : (F x).mean2 = 0 := by
  rw [Filtration2.mean2, extendedGroupLaw_eq_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem norm_eq2 (hx : Q x) (hI : x.AdaptedTo I) : norm2 (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (normOf_nonneg _) (PartitionPath.norm_nonneg2 x), Filtration2.norm_sq_eq_integral_sq, extendedGroupLaw_eq_gaussian h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem val_step_embed (hx : Q x) (hI : x.AdaptedTo I) (b : ℝ) :
    FiniteRankModel.size2 ((F x).step b) = scaledGaussianTail x.norm b := by
  rw [← FiniteRankModel.val_eq_dim, ← Filtration2.distribution_Ici, extendedGroupLaw_eq_gaussian h hx hI, GaussianLimits.gaussian_map_Ici_eq]

theorem embed_base_eq_zero (h₀ : Q PartitionPath.zeroPath) : F PartitionPath.zeroPath = 0 := by
  exact normOf_eq_zero.1 ((norm_eq2 h h₀ (PartitionPath.topPath_adapted (I := ∅))).trans PartitionPath.norm_zero2)

theorem inner_eq_integral_mul (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' := by
  rw [pairing2, norm_eq2 h hx hc.1, norm_eq2 h hx' hc.2.1, dist_eq2 h hx hx' hc, PartitionPath.dist_sq_eq_pairings hc.1 hc.2.1,
    hc.1.norm_sq_eq_pairing, hc.2.1.norm_sq_eq_pairing]
  ring

theorem scale_eq_smul (hQ : ChainClosure Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.rescaleTime ξ) = ξ • F x := by
  obtain ⟨J, hJ⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := hJ.compatible_scales pos one_pos
  have d := hJ.dist_scale_scale2 pos one_pos
  rw [PartitionPath.scale_one] at hc d
  exact GaussianLimits.eq_smul_of_norm_dist
    (by rw [norm_eq2 h (hQ.scale hx pos) (hJ.rescaleTime pos), norm_eq2 h hx hJ,
      (hQ.plus hx).norm_scale pos])
    (by rw [dist_eq2 h (hQ.scale hx pos) hx hc, d, norm_eq2 h hx hJ])

theorem integratedColumnDimension_pair (hm : M.mass2 = 1) (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x')
    (ϑ : ℝ) :
    integratedColumnDimension F (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := exists_gaussianPair_quantile_dist h hx hx' hc
  simp only [integrated_column_dimension_eq_integral, PathScheme.pairOfPaths, apply_ite F]
  rw [pair_integral_eq_hinge_integral hm (F x) (state_comparison_of_same_subset h hx' hc.2.1) ϑ, hl, integral_hinge_gaussianPair hd]

theorem map_box_of_quantile_inner_add {w y z : PartitionPath N} (hw : Q w) (hy : Q y) (hz : Q z)
    (copyTailWeight : PartitionPath.ComparableOn I w y) (wz : PartitionPath.ComparableOn I w z) (yz : PartitionPath.ComparableOn I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.AdaptedTo I →
      PartitionPath.quantileInner I w u = ϱ * PartitionPath.quantileInner I z u + PartitionPath.quantileInner I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have hAddAtW := add w copyTailWeight.1
  rw [PartitionPath.pairing_comm I z w, PartitionPath.pairing_comm I y w] at hAddAtW
  have box : norm2 ((ϱ • F z) ⊞₂ F y) ^ 2 = PartitionPath.quantileInner I w w := by
    rw [normOf_box_sq, normOf_smul, inner_smul_left2, norm_eq2 h hz yz.2.1, norm_eq2 h hy yz.1,
      inner_eq_integral_mul h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.norm_sq_eq_pairing + yz.1.norm_sq_eq_pairing - hAddAtW - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * PartitionPath.pairing_comm I y z
  refine eq_add_of_norm_le (le_of_eq ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1
    (by rw [box, norm_eq2 h hw copyTailWeight.1, copyTailWeight.1.norm_sq_eq_pairing]))) (le_of_eq ?_)
  rw [box, inner_smul_right2, inner_eq_integral_mul h hw hz wz, inner_eq_integral_mul h hw hy copyTailWeight]
  linear_combination hAddAtW

end AuxiliaryTheory.BoxCover
