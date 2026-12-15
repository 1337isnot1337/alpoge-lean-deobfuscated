/- Reading edition
Uses open approximation and logarithmic distance estimates to extend an interpolation
bound for adjacent cones from open windows to measurable windows.
-/

module
public import P.AuxiliaryBounds.I.InterpolatedConeGramBound
public import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_admissibleWindow (hW : StandardWindowConventions) : IsOpen (admissibleInterval p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem exists_open_superset_logMeasure_lt (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ admissibleInterval p ∧ (logMeasure p).real (V \ U) < ρ := by
  haveI := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  obtain ⟨V₀, hUSubsetV, hVOpen, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ admissibleInterval p, hVOpen.inter (isOpen_admissibleWindow hW), fun x hx => ⟨hUSubsetV hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : logMeasure p ((V₀ ∩ admissibleInterval p) \ U) ≤ logMeasure p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem logDistSq_bounds_of_subset (hW : StandardWindowConventions) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hVSubsetWindow : V ⊆ admissibleInterval p) :
    weightDistSq p (indicatorWeight V) (indicatorWeight U) ≤ (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) ∧
      weightDistSq p (indicatorWeight U) (indicatorWeight V) ≤ (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) := by
  haveI := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  have hConjugateDiffSqLe : ∀ μ, ((indicatorWeight V μ : ℝ) - indicatorWeight U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have hMuMemV := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold indicatorWeight
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem hMuMemV]
      simp
    · by_cases hMuMemV : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨hMuMemV, hμU⟩)]
        unfold indicatorWeight
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem hMuMemV]
        have h1 := mem_window_bounds hW (hVSubsetWindow hMuMemV)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => hMuMemV h.1]
        unfold indicatorWeight
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem hMuMemV]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (logMeasure p) :=
    (integrable_const _).indicator (hV.diff hU)
  have hIndicatorIntegral : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂logMeasure p = (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold weightDistSq
    rw [← hIndicatorIntegral]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall hConjugateDiffSqLe)
  · unfold weightDistSq
    rw [← hIndicatorIntegral]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((indicatorWeight U μ : ℝ) - indicatorWeight V μ) ^ 2 ≤ _
    rw [show ((indicatorWeight U μ : ℝ) - indicatorWeight V μ) ^ 2 = ((indicatorWeight V μ : ℝ) - indicatorWeight U μ) ^ 2 by ring]
    exact hConjugateDiffSqLe μ

theorem inv_card_le_one_sub_inv_card {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have hThreeLeCardN : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hThreeLeCardN
  push_cast
  linarith

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem fibreInterp_adjacentCone_eq_smul (hW : StandardWindowConventions) {V : Set ℝ} (hV : IsOpen V) (hVSubsetWindow : V ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (adjacentCone S n m (indicatorWeight V) E₁ E₂) s = (N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight V) E₁ E₂ s := by
  have hε := inv_card_le_one_sub_inv_card hk
  have hkAux4 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine TensorConstruction.eq_of_norm_sq_le_and_le_gram ?_ (interpolated_cone_norm_sq_le_gram S hW hV hVSubsetWindow hm hk hE s)
  have hEstimateAtS := norm_fibreInterp_layer_le S hW hV.measurableSet hVSubsetWindow hm hk hE s
  rw [← paired_set_cone_eq_interpolated S V hkAux4 s, normSq_smul_shiftedStep_split S hW hV.measurableSet hVSubsetWindow hm hε hE (N.card : ℝ≥0) s]
  refine hEstimateAtS.trans (le_of_eq ?_)
  have hCardNe2 : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub hkAux4]
  push_cast
  field_simp
  ring

theorem projective_indicator_estimate (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 ((N.card : ℝ≥0) • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      pairing2 (fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := inv_card_le_one_sub_inv_card hk
  have hkAux4 : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have hCardNe2 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hConjugateUProperty := bounded_window_weight_of_set hW hU hUI
  have key : fibreInterp p N (adjacentCone S n m (indicatorWeight U) E₁ E₂) s =
      (N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with hRhoDef
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, hVSubsetWindow, hDiffMeasureLt⟩ := exists_open_superset_logMeasure_lt hW hU hUI (div_pos hρ hp0)
    obtain ⟨hConjugateDiffProperty, hConjugateDiffBound⟩ := logDistSq_bounds_of_subset hW hU hVo.measurableSet hUV hVSubsetWindow
    have hScaledMeasureLeRho : (p : ℝ) ^ 2 * (logMeasure p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at hDiffMeasureLt
      linarith
    have hConjugateVProperty := bounded_window_weight_of_set hW hVo.measurableSet hVSubsetWindow
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have hRhoScaleEq : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [hRhoDef]
      field_simp
    have hPointwiseDistLe : ∀ v, dist (adjacentCone S n m (indicatorWeight U) E₁ E₂ v) (adjacentCone S n m (indicatorWeight V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [dist_sq_adjacent_cone S hConjugateUProperty hConjugateVProperty hm hE v, ← hRhoScaleEq]
      have h0 : 0 ≤ weightDistSq p (indicatorWeight U) (indicatorWeight V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [hConjugateDiffBound, hScaledMeasureLeRho]
    have hDistAtSBound : dist (interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight V) E₁ E₂ s)
        (interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [dist_sq_interpolated_cone S hConjugateVProperty hConjugateUProperty hm hkAux4 hE s, ← hRhoScaleEq]
      have h0 : 0 ≤ weightDistSq p (indicatorWeight V) (indicatorWeight U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hkAux4
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [hConjugateDiffProperty, hScaledMeasureLeRho]
    calc dist (fibreInterp p N (adjacentCone S n m (indicatorWeight U) E₁ E₂) s)
          ((N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s)
        ≤ dist (fibreInterp p N (adjacentCone S n m (indicatorWeight U) E₁ E₂) s) (fibreInterp p N (adjacentCone S n m (indicatorWeight V) E₁ E₂) s) +
            dist (fibreInterp p N (adjacentCone S n m (indicatorWeight V) E₁ E₂) s)
              ((N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((ImportedGap.dist_fibre_interp_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ => hPointwiseDistLe v)) ?_
          rw [fibreInterp_adjacentCone_eq_smul S hW hVo hVSubsetWindow hm hk hE s, MetricCone.dist_smul_smul]
          exact mul_le_mul_of_nonneg_left hDistAtSBound (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← paired_set_cone_eq_interpolated S U hkAux4 s] at key
  have hFibreInterpEq : fibreInterp p N (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [hFibreInterpEq, inner_self]

end ZeroEstimates.Cone
