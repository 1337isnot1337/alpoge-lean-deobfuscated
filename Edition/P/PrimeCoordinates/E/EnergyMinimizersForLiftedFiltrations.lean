/- Reading edition
Proves evaluation maps are norm preserving and Gram increasing, bounds degree defects, and
establishes existence and properties of strict minimizers of the penalized energy,
including Lipschitz dependence on data.
-/

module

public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
import P.PrimeCoordinates.D.DegreePenaltiesAndSupportingFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

namespace EvaluationTransfer
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalAt_step (s : K) (ξ : Filtration2 L.S) (a : ℝ) : (L.evalAt s ξ).step a = L.ev s (ξ.step a) := rfl

theorem evalAt_constantFiltration (s : K) (x : M.F) : L.evalAt s (L.constantFiltration x) = x :=
  Filtration2.ext (funext fun a => L.ev_constantLift s (x.step a))

theorem totalDegree_constantFiltration (x : M.F) : L.totalDegree2 (L.constantFiltration x) = 0 :=
  (lintegral_congr fun a => L.energy_basic_eq_zero (x.step a)).trans lintegral_zero

private theorem evalAt_zero (s : K) : L.evalAt s 0 = 0 := by
  ext a
  rw [evalAt_step, Filtration2.zero_step, Filtration2.zero_step, apply_ite (L.ev s), L.evTop, L.eval_bot]

private theorem totalDegree_zero2 : L.totalDegree2 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [Filtration2.zero_step, apply_ite L.dg, L.degree_is_submodular.top, L.degree_is_submodular.bot, ite_self]

theorem evalAt_smul (s : K) (c : ℝ≥0) (ξ : Filtration2 L.S) : L.evalAt s (c • ξ) = c • L.evalAt s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', evalAt_zero]
  · ext a
    rw [evalAt_step, Filtration2.smul_step_of_ne_zero hc, Filtration2.smul_step_of_ne_zero hc, evalAt_step]

theorem evalAt_translate (s : K) (c : ℝ) (ξ : Filtration2 L.S) : L.evalAt s (ξ.translate2 c) = (L.evalAt s ξ).translate2 c := rfl

theorem norm_evalAt (s : K) (ξ : Filtration2 L.S) : norm2 (L.evalAt s ξ) = norm2 ξ := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2

private theorem gram_le_gram_evalAt (s : K) (ξ ζ : Filtration2 L.S) : pairing2 ξ ζ ≤ pairing2 (L.evalAt s ξ) (L.evalAt s ζ) :=
  (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ζ).1

theorem dist_evalAt_le (s : K) (ξ ζ : Filtration2 L.S) : dist (L.evalAt s ξ) (L.evalAt s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, norm_evalAt, norm_evalAt]
  linarith [L.gram_le_gram_evalAt s ξ ζ]

theorem evalAt_bounded_iff (s : K) {ξ : Filtration2 L.S} : IsBoundedBy (L.evalAt s ξ) R ↔ IsBoundedBy ξ R := by
  refine ⟨fun h => ⟨CompleteValuedLattice.eq_top_of_mass_le_val ?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos2 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [mass2, ← L.val_apply2 s, ← L.val_apply2 s, ← evalAt_step, h.1, L.evTop]
  · rw [← L.val_apply2 s, ← evalAt_step, h.2 a ha, CompleteValuedLattice.val_bot]
  · rw [evalAt_step, h.1, L.evTop]
  · rw [evalAt_step, h.2 a ha, L.eval_bot]

theorem totalDegree_smul (c : ℝ≥0) (ξ : Filtration2 L.S) : L.totalDegree2 (c • ξ) = c * L.totalDegree2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', totalDegree_zero2, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.degree_is_submodular.measurable_localPairing_step ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [totalDegree2, Filtration2.smul_step_of_ne_zero hc, div_eq_mul_inv, h]

theorem totalDegree_translate (c : ℝ) (ξ : Filtration2 L.S) : L.totalDegree2 (ξ.translate2 c) = L.totalDegree2 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem totalDegree_box_le {ξ ζ : Filtration2 L.S} (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) : L.totalDegree2 (ξ ⊞₂ ζ) ≤ L.totalDegree2 ξ + L.totalDegree2 ζ :=
  L.degree_is_submodular.lintegral_add_le L.mass_eq_one2 hξ hζ

private theorem sum_gram_indicator_defect_le {ξ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (h₁ : L.totalDegree2 ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (pairing2 (Filtration2.indicator2 (L.ev s y)) (L.evalAt s ξ) - pairing2 (Filtration2.indicator2 y) ξ) ≤
      (L.totalDegree2 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.transferCost s (ξ.step a) y) volume (-R) R := fun s =>
    (intervalIntegrable_val_step_inf (L.evalAt s ξ) (L.ev s y) _ _).sub (intervalIntegrable_val_step_inf ξ y _ _)
  have tensorPowBinomTerm : ∀ s, pairing2 (Filtration2.indicator2 (L.ev s y)) (L.evalAt s ξ) - pairing2 (Filtration2.indicator2 y) ξ = ∫ a in -R..R, L.transferCost s (ξ.step a) y := by
    intro s
    rw [inner_comm, inner_comm _ ξ, ((L.evalAt_bounded_iff s).2 hξ).inner_indicator_add_eq_step_sum hR, hξ.inner_indicator_add_eq_step_sum hR, L.val_apply2, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrable_val_step_inf _ _ _ _)
        (intervalIntegrable_val_step_inf _ _ _ _)]
    rfl
  have hD := (integrable_degree_step h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((degree_step_ne_top_ae h₁).mono fun a ha => by
      have := sum_transfer_cost_le_degree_defect ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    interval_integral_degree_step hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [tensorPowBinomTerm]
  linarith

theorem sum_gram_evalAt_defect_le {ξ ζ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) (h₁ : L.totalDegree2 ξ ≠ ∞)
    (h₂ : L.totalDegree2 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ) ≤ 2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => pairing2 (Filtration2.indicator2 (L.ev s (ξ.step a))) (L.evalAt s ζ) -
      pairing2 (Filtration2.indicator2 (ξ.step a)) ζ) volume (-R) R := fun s =>
    (Filtration2.intervalIntegrable_inner_indicator (L.evalAt s ξ) _ _ _).sub (Filtration2.intervalIntegrable_inner_indicator ξ _ _ _)
  have tensorPowBinomTerm : ∀ s, pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ =
      ∫ a in -R..R, (pairing2 (Filtration2.indicator2 (L.ev s (ξ.step a))) (L.evalAt s ζ) - pairing2 (Filtration2.indicator2 (ξ.step a)) ζ) := by
    intro s
    have hs := (L.evalAt_bounded_iff s).2 hξ
    rw [Filtration2.inner_eq_integral_of_step_bounds hR hs.1 hs.2, Filtration2.inner_eq_integral_of_step_bounds hR hξ.1 hξ.2, evalAt, evalAt, Filtration2.degree_map2, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (Filtration2.intervalIntegrable_inner_indicator _ _ _ _)
        (Filtration2.intervalIntegrable_inner_indicator _ _ _ _)]
    rfl
  have hD := ((integrable_degree_step h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.totalDegree2 ζ).toReal)).add hD)
    (ae_restrict_of_ae ((degree_step_ne_top_ae h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.sum_gram_indicator_defect_le hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, interval_integral_degree_step hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [tensorPowBinomTerm]
  linarith

theorem expect_gram_evalAt_defect_le {ξ ζ : Filtration2 L.S} (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R)
    (h₁ : L.totalDegree2 ξ ≠ ∞) (h₂ : L.totalDegree2 ζ ≠ ∞) :
    (𝔼 i, (pairing2 (L.evalAt (ν i) ξ) (L.evalAt (ν i) ζ) - pairing2 ξ ζ)) ≤
      π * (2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal)) :=
  hν.expect_le_mul_of_sum_le (f := fun s => pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ) (fun s => sub_nonneg.2 (L.gram_le_gram_evalAt s ξ ζ))
    (L.sum_gram_evalAt_defect_le hR hξ hζ h₁ h₂)

theorem dist_evalAt_box_sq_le (s : K) (ξ ζ : Filtration2 L.S) : dist (L.evalAt s (ξ ⊞₂ ζ)) (L.evalAt s ξ ⊞₂ L.evalAt s ζ) ^ 2 ≤
    2 * (pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ) := by
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := CompleteCATZeroSpace.dist_sq_interp_le ξ ζ ξ hHalfMem
  have h₂ := CompleteCATZeroSpace.dist_sq_interp_le ξ ζ ζ hHalfMem
  have cn := CompleteCATZeroSpace.dist_sq_interp_le (L.evalAt s ξ) (L.evalAt s ζ) (L.evalAt s (CompleteCATZeroSpace.mid ξ ζ)) hHalfMem
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.dist_evalAt_le s (CompleteCATZeroSpace.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.dist_evalAt_le s (CompleteCATZeroSpace.mid ξ ζ) ζ) 2
  have e₁ := dist_sq_eq_norm_sq_sub_inner ξ ζ
  have e₂ := dist_sq_eq_norm_sq_sub_inner (L.evalAt s ξ) (L.evalAt s ζ)
  rw [norm_evalAt, norm_evalAt] at e₂
  rw [dist_self, dist_comm ξ (CompleteCATZeroSpace.interp _ _ _), ← CompleteCATZeroSpace.mid] at h₁
  rw [dist_self, dist_comm ζ (CompleteCATZeroSpace.interp _ _ _), dist_comm ζ ξ, ← CompleteCATZeroSpace.mid] at h₂
  rw [← CompleteCATZeroSpace.mid] at cn
  rw [box, box, evalAt_smul, dist_smul_smul2, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem penalizedEnergy_eq (z : ι → M.F) (ξ : Filtration2 L.S) :
    L.penalizedEnergy ν ϑ z ξ = (𝔼 i, norm2 (z i) ^ 2) / 2 - L.penalizedCorrelation ν ϑ z ξ + norm2 ξ ^ 2 / 2 := by
  simp only [penalizedEnergy, penalizedCorrelation, dist_sq_eq_norm_sq_sub_inner, norm_evalAt, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem isStrictMinimizer_iff {z : ι → M.F} {ξ : Filtration2 L.S} : L.IsStrictMinimizer ν ϑ z ξ ↔ L.totalDegree2 ξ ≠ ∞ ∧
    ∀ ζ, L.totalDegree2 ζ ≠ ∞ → L.penalizedCorrelation ν ϑ z ζ - pairing2 ζ ξ ≤ L.penalizedCorrelation ν ϑ z ξ - norm2 ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [penalizedEnergy_eq, penalizedEnergy_eq, dist_sq_eq_norm_sq_sub_inner]
  constructor <;> intro h <;> linarith

private theorem inner_indicator_top {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) : pairing2 (Filtration2.indicator2 ⊤) x = x.mean2 := by
  have e : (Filtration2.indicator2 ⊤ : Filtration2 L) = Filtration2.const 1 := by
    ext a
    rw [Filtration2.step_indicator, Filtration2.step_const]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, Filtration2.inner_const_left, one_mul]

private theorem intervalIntegrable_gram_indicator (s : K) (ξ : Filtration2 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => pairing2 (Filtration2.indicator2 (L.ev s (ξ.step c))) y) volume a b :=
  Filtration2.intervalIntegrable_inner_indicator (L.evalAt s ξ) y a b

omit [Nonempty ι] in
private theorem intervalIntegrable_shiftedStep (z : ι → M.F) (ξ : Filtration2 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.component2 ν z (ξ.step c)) volume a b := by
  simp only [component2, Fintype.expect_eq_sum_div_card, inner_comm (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrable_gram_indicator (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem penalizedCorrelation_eq_integral (z : ι → M.F) {ξ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (h : L.totalDegree2 ξ ≠ ∞) :
    L.penalizedCorrelation ν ϑ z ξ = -R * L.component2 ν z ⊤ + ∫ a in -R..R, (L.component2 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have tensorPowBinomTerm : ∀ i, pairing2 (z i) (L.evalAt (ν i) ξ) =
      -R * pairing2 (z i) (Filtration2.indicator2 ⊤) + ∫ a in -R..R, pairing2 (Filtration2.indicator2 (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.evalAt_bounded_iff (ν i)).2 hξ
    rw [inner_comm, Filtration2.inner_eq_integral_of_step_bounds hR hs.1 hs.2, inner_comm (z i), inner_indicator_top]
    rfl
  rw [intervalIntegral.integral_sub (L.intervalIntegrable_shiftedStep z ξ _ _)
    ((integrable_degree_step h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    interval_integral_degree_step hξ h, penalizedCorrelation, ← add_sub_assoc]
  simp only [tensorPowBinomTerm, component2, L.evTop, Finset.expect_add_distrib, ← Finset.mul_expect, inner_comm (z _) (Filtration2.indicator2 (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.intervalIntegrable_gram_indicator (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem correlation_le_of_bounded (hComparisonStep : 0 ≤ ϑ) {z : ι → M.F} {h : Filtration2 L.S}
    (H : ∀ (ζ : Filtration2 L.S) (A : ℝ≥0), IsBoundedBy ζ A → L.totalDegree2 ζ ≠ ∞ → L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 h ζ) {ζ : Filtration2 L.S}
    (hζ : L.totalDegree2 ζ ≠ ∞) : L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 h ζ := by
  have ev : ∀ s, Continuous (L.evalAt s) := fun s =>
    (LipschitzWith.mk_one (L.dist_evalAt_le s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, pairing2 (z i) (L.evalAt (ν i) ξ)) - ϑ * (L.totalDegree2 ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuous_gram _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_truncate ζ))
    (((continuous_gram h).tendsto ζ).comp (tendsto_truncate ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (IsBoundedBy.truncate2 n ζ) (ne_top_of_le_ne_top hζ (filtration_degree_truncate_le n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (filtration_degree_truncate_le n ζ)) hComparisonStep) _

theorem exists_constrained_minimizer (hν : HasBoundedFibers ν π) (hComparisonStep : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, IsBoundedBy (z i) R) : ∃ ξ, L.IsStrictMinimizer ν ϑ z ξ ∧ IsBoundedBy ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.exists_supporting_filtration hν hComparisonStep hR hπ hz
  have top : L.component2 ν z ⊤ = h.mean2 := by
    have e := (heq (-R)).2
    rwa [hh.1, L.degree_is_submodular.top, ENNReal.toReal_zero, mul_zero, sub_zero, inner_indicator_top] at e
  have fin : L.totalDegree2 h ≠ ∞ := by
    refine filtration_degree_ne_top hh (fun a => (heq a).1) ?_
    have int := ((L.intervalIntegrable_shiftedStep (ν := ν) z h (-R) R).sub
      (Filtration2.intervalIntegrable_inner_indicator h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ hComparisonStep.ne'] using int
  have self : L.penalizedCorrelation ν ϑ z h = norm2 h ^ 2 := by
    simp only [L.penalizedCorrelation_eq_integral z hR hh fin, ← inner_self, Filtration2.inner_eq_integral_of_step_bounds hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.isStrictMinimizer_iff.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, inner_comm]
  refine L.correlation_le_of_bounded hComparisonStep.le (fun ζ A hA hζ => ?_) hζ
  rw [L.penalizedCorrelation_eq_integral z A.coe_nonneg hA hζ, inner_comm, Filtration2.inner_eq_integral_of_step_bounds A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.intervalIntegrable_shiftedStep z ζ _ _).sub ((integrable_degree_step hζ).intervalIntegrable.const_mul ϑ))
    (Filtration2.intervalIntegrable_inner_indicator ζ h _ _) ?_)
  exact ae_restrict_of_ae ((degree_step_ne_top_ae hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ combined : Filtration2 L.S}

theorem IsStrictMinimizer.correlation_eq_norm_sq (h : L.IsStrictMinimizer ν ϑ z ξ) : L.penalizedCorrelation ν ϑ z ξ = norm2 ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.isStrictMinimizer_iff.1 h
  have h₀ := h 0 (by rw [totalDegree_zero2]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [totalDegree_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.penalizedCorrelation ν ϑ z 0 = 0 := by simp [penalizedCorrelation, evalAt_zero, totalDegree_zero2, inner_zero_right2]
  have e₂ : L.penalizedCorrelation ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.penalizedCorrelation ν ϑ z ξ := by
    simp only [penalizedCorrelation, evalAt_smul, totalDegree_smul, inner_smul_right2, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, inner_zero_left2] at h₀
  rw [e₂, inner_smul_left2, inner_self, NNReal.coe_ofNat] at h₂
  linarith

theorem IsStrictMinimizer.correlation_le_gram (h : L.IsStrictMinimizer ν ϑ z ξ) {ζ : Filtration2 L.S} (hζ : L.totalDegree2 ζ ≠ ∞) : L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 ζ ξ := by
  linarith [(L.isStrictMinimizer_iff.1 h).2 ζ hζ, h.correlation_eq_norm_sq]

theorem IsStrictMinimizer.energy_le_mean_norm_sq (h : L.IsStrictMinimizer ν ϑ z ξ) : L.penalizedEnergy ν ϑ z ξ ≤ (𝔼 i, norm2 (z i) ^ 2) / 2 := by
  rw [penalizedEnergy_eq, h.correlation_eq_norm_sq]
  linarith [sq_nonneg (norm2 ξ)]

theorem IsStrictMinimizer.profile_le_add_abs (h : L.IsStrictMinimizer ν ϑ z ξ) (h' : L.IsStrictMinimizer ν ϑ z' combined) : dist ξ combined ≤ 𝔼 i, dist (z i) (z' i) := by
  have hGramAvg : (𝔼 i, (pairing2 (z i) (L.evalAt (ν i) ξ) - pairing2 (z' i) (L.evalAt (ν i) ξ) - pairing2 (z i) (L.evalAt (ν i) combined) +
      pairing2 (z' i) (L.evalAt (ν i) combined))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ combined :=
    Finset.expect_le_expect fun i _ =>
      (inner_four_point_le _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.dist_evalAt_le _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at hGramAvg
  have h₁ := h.correlation_le_gram h'.1
  have h₂ := h'.correlation_le_gram h.1
  have h₃ := h.correlation_eq_norm_sq
  have h₄ := h'.correlation_eq_norm_sq
  have sq : dist ξ combined * dist ξ combined ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ combined := by
    rw [← sq, dist_sq_eq_norm_sq_sub_inner]
    rw [inner_comm] at h₁
    simp only [penalizedCorrelation] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := combined)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem dist_mapFiltration (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit A) = FiniteRankModel.size2 A)
    (x y : M.F) : dist (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) = dist x y :=
  Filtration2.dist_map_of_preserves_inf _ _ _ (map_inf (φ.app Unit)) x y

private theorem exists_lifted_endomorphism (L : EvaluationTransfer M hM) (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ.app ι A) = FiniteRankModel.size2 A) :
    ∃ Ψ : Filtration2 L.S → Filtration2 L.S, Isometry Ψ ∧ (∀ ζ s, L.evalAt s (Ψ ζ) = FiniteRankModel.mapFiltration φ (hφ Unit) (L.evalAt s ζ)) ∧
      (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧ ∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R := by
  obtain ⟨ψ, hMapBot, hEval, hPushCompat⟩ := L.push φ hφ
  refine ⟨Filtration2.map2 (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) hMapBot ψ.map_top',
    Isometry.of_dist_eq (Filtration2.dist_map_of_preserves_inf _ _ _ (map_inf ψ)), fun ζ s => Filtration2.ext (funext fun a => hEval s _),
    fun ζ => lintegral_mono fun a => hPushCompat _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [Filtration2.step_map, h.1]; exact ψ.map_top'
  · rw [Filtration2.step_map, h.2 a ha]; exact ψ.map_bot'

theorem lifted_endomorphisms_compatible (L : EvaluationTransfer M hM) (φ φ' : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ.app ι A) = FiniteRankModel.size2 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ'.app ι A) = FiniteRankModel.size2 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : Filtration2 L.S → Filtration2 L.S, Isometry Ψ ∧ (∀ ζ s, L.evalAt s (Ψ ζ) = FiniteRankModel.mapFiltration φ (hφ Unit) (L.evalAt s ζ)) ∧
      (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧ (∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : Filtration2 L.S), 0 ≤ ϑ →
        L.IsStrictMinimizer ν ϑ z ζ → L.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.exists_lifted_endomorphism φ hφ
  obtain ⟨auxMap, -, hLiftEval, hLiftCompat, -⟩ := L.exists_lifted_endomorphism φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' hComparisonStep h h' => ?_⟩
  have back : ∀ x, FiniteRankModel.mapFiltration φ' (hφ' Unit) (FiniteRankModel.mapFiltration φ (hφ Unit) x) = x := fun x =>
    Filtration2.ext (funext fun a => inv _)
  have h₁ : L.penalizedEnergy ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.penalizedEnergy ν ϑ z ζ := by
    simp only [penalizedEnergy, ev, dist_mapFiltration]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.penalizedEnergy ν ϑ z (auxMap ζ') ≤ L.penalizedEnergy ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) ζ' := by
    simp only [penalizedEnergy, hLiftEval, ← dist_mapFiltration φ' (hφ' Unit) (FiniteRankModel.mapFiltration φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, hLiftCompat ζ']
  have h₃ := h.2 (auxMap ζ') (ne_top_of_le_ne_top h'.1 (hLiftCompat ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (auxMap ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end EvaluationTransfer

end AuxiliaryTheory.PrimeCoordinates
