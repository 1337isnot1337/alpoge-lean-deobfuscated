/- Reading edition
Studies evaluation maps on filtrations and their total degree, proving contraction,
scaling and convexity bounds, and uses them to show that strict minimizers of a penalized
correlation energy exist, are unique-like and are Lipschitz in data.
-/

module

public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
import P.PrimeCoordinates.S.SubmodularDegreePenalizedAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

namespace EvaluationTransfer
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalAt_step (s : K) (ξ : Filtration2 L.S) (a : ℝ) :
    (L.evalAt s ξ).step a = L.ev s (ξ.step a) := rfl
theorem evalAt_constantFiltration (s : K) (x : M.F) : L.evalAt s (L.constantFiltration x) = x := by
  exact Filtration2.ext (funext fun a => L.evalConstantLift s _)
theorem totalDegree_constantFiltration (x : M.F) : L.totalDegree2 (L.constantFiltration x) = 0 := by
  simp [totalDegree2, constantFiltration, L.energy_basic_eq_zero]
private theorem evalAt_zero (s : K) : L.evalAt s 0 = 0 := by
  exact Filtration2.map_zero3 _ _ _
private theorem totalDegree_zero2 : L.totalDegree2 0 = 0 := by
  simp [totalDegree2, Filtration2.zero_step, apply_ite L.dg, L.degree_is_submodular.top, L.degree_is_submodular.bot]
theorem evalAt_smul (s : K) (c : ℝ≥0) (ξ : Filtration2 L.S) : L.evalAt s (c • ξ) = c • L.evalAt s ξ := by
  exact Filtration2.map_smul2 _ _ _ c ξ
theorem evalAt_translate (s : K) (c : ℝ) (ξ : Filtration2 L.S) :
    L.evalAt s (ξ.translate2 c) = (L.evalAt s ξ).translate2 c := rfl
theorem norm_evalAt (s : K) (ξ : Filtration2 L.S) : norm2 (L.evalAt s ξ) = norm2 ξ := by
  exact (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2
private theorem gram_le_gram_evalAt (s : K) (ξ ζ : Filtration2 L.S) : pairing2 ξ ζ ≤ pairing2 (L.evalAt s ξ) (L.evalAt s ζ) := by
  exact (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ζ).1
theorem dist_evalAt_le (s : K) (ξ ζ : Filtration2 L.S) : dist (L.evalAt s ξ) (L.evalAt s ζ) ≤ dist ξ ζ := by
  have h := (Filtration2.lipschitz_map (L.ev s) (L.val_apply2 s) (L.evalTop2 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem evalAt_bounded_iff (s : K) {ξ : Filtration2 L.S} : IsBoundedBy (L.evalAt s ξ) R ↔ IsBoundedBy ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => CompleteValuedLattice.eq_top_of_total_le (by
      rw [← L.val_apply2 s x, h, L.valueEqOne, ← hM]; exact le_rfl),
      fun h => h ▸ L.evalTop2 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq (by rw [← L.val_apply2 s x, h, CompleteValuedLattice.val_bot])),
      fun h => h ▸ L.eval_bot s⟩
  simp only [IsBoundedBy, evalAt, Filtration2.step_map, top, bot]
theorem totalDegree_smul (c : ℝ≥0) (ξ : Filtration2 L.S) : L.totalDegree2 (c • ξ) = c * L.totalDegree2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul', totalDegree_zero2, ENNReal.coe_zero, zero_mul]
  · simp only [totalDegree2, Filtration2.smul_step_of_ne_zero hc, div_eq_inv_mul]
    rw [← lintegral_map (L.degree_is_submodular.measurable_comp_step ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem totalDegree_translate (c : ℝ) (ξ : Filtration2 L.S) : L.totalDegree2 (ξ.translate2 c) = L.totalDegree2 ξ := by
  simp only [totalDegree2, Filtration2.step_translate]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem totalDegree_box_le {ξ ζ : Filtration2 L.S} (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) :
    L.totalDegree2 (ξ ⊞₂ ζ) ≤ L.totalDegree2 ξ + L.totalDegree2 ζ := by
  exact L.degree_is_submodular.lintegral_add_le L.valueEqOne hξ hζ
private theorem sum_gram_indicator_defect_le {ξ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (h₁ : L.totalDegree2 ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (pairing2 (Filtration2.indicator2 (L.ev s y)) (L.evalAt s ξ) - pairing2 (Filtration2.indicator2 y) ξ) ≤
      (L.totalDegree2 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, pairing2 (Filtration2.indicator2 (L.ev s y)) (L.evalAt s ξ) - pairing2 (Filtration2.indicator2 y) ξ =
      ∫ a in -R..R, L.transferCost s (ξ.step a) y := by
    intro s _
    rw [MetricCone.inner_comm (Filtration2.indicator2 (L.ev s y)), MetricCone.inner_comm (Filtration2.indicator2 y),
      ((L.evalAt_bounded_iff s).2 hξ).inner_indicator_add_eq_step_sum hR, hξ.inner_indicator_add_eq_step_sum hR, L.val_apply2, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrable_val_step_inf (L.evalAt s ξ) (L.ev s y) _ _)
        (intervalIntegrable_val_step_inf ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.transferCost s (ξ.step a) y) volume (-R) R :=
    fun s _ => (intervalIntegrable_val_step_inf (L.evalAt s ξ) (L.ev s y) _ _).sub
      (intervalIntegrable_val_step_inf ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.transferCost s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((integrable_degree_step h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [degree_step_ne_top_ae h₁] with a ha
        have := sum_transfer_cost_le_degree_defect ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (integrable_degree_step h₁).intervalIntegrable
        intervalIntegrable_const, interval_integral_degree_step hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem sum_gram_evalAt_defect_le {ξ ζ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R)
    (h₁ : L.totalDegree2 ξ ≠ ∞)
    (h₂ : L.totalDegree2 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ) ≤
      2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal) := by
  have e : ∀ s ∈ T, pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ = ∫ a in -R..R,
      (pairing2 (Filtration2.indicator2 ((L.evalAt s ξ).step a)) (L.evalAt s ζ) - pairing2 (Filtration2.indicator2 (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.evalAt_bounded_iff s).2 hξ
    rw [Filtration2.inner_eq_integral_of_step_bounds hR hs.1 hs.2, Filtration2.inner_eq_integral_of_step_bounds hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (Filtration2.intervalIntegrable_inner_indicator _ _ _ _)
        (Filtration2.intervalIntegrable_inner_indicator ξ ζ _ _),
      show (L.evalAt s ζ).mean2 = ζ.mean2 from Filtration2.degree_map2 _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => pairing2 (Filtration2.indicator2 ((L.evalAt s ξ).step a)) (L.evalAt s ζ) -
      pairing2 (Filtration2.indicator2 (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (Filtration2.intervalIntegrable_inner_indicator _ _ _ _).sub (Filtration2.intervalIntegrable_inner_indicator _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    pairing2 (Filtration2.indicator2 ((L.evalAt s ξ).step a)) (L.evalAt s ζ) - pairing2 (Filtration2.indicator2 (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.totalDegree2 ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((integrable_degree_step h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [degree_step_ne_top_ae h₁] with a ha using L.sum_gram_indicator_defect_le hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((integrable_degree_step h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, interval_integral_degree_step hξ h₁, smul_eq_mul]
      ring
theorem expect_gram_evalAt_defect_le {ξ ζ : Filtration2 L.S} (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R)
    (hζ : IsBoundedBy ζ R)
    (h₁ : L.totalDegree2 ξ ≠ ∞) (h₂ : L.totalDegree2 ζ ≠ ∞) :
    (𝔼 i, (pairing2 (L.evalAt (ν i) ξ) (L.evalAt (ν i) ζ) - pairing2 ξ ζ)) ≤
      π * (2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal)) := by
  exact hν.expect_le_mul_of_sum_le (f := fun s => pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ)
    (fun s => sub_nonneg.2 (L.gram_le_gram_evalAt s ξ ζ)) fun T => L.sum_gram_evalAt_defect_le hR hξ hζ h₁ h₂ T
theorem dist_evalAt_box_sq_le (s : K) (ξ ζ : Filtration2 L.S) : dist (L.evalAt s (ξ ⊞₂ ζ)) (L.evalAt s ξ ⊞₂ L.evalAt s ζ) ^ 2 ≤
    2 * (pairing2 (L.evalAt s ξ) (L.evalAt s ζ) - pairing2 ξ ζ) := by
  have h1 := MetricCone.inner_box_left_of_compatible (L.evalAt s (ξ ⊞₂ ζ)) (L.evalAt s ξ) (L.evalAt s ζ)
  have h2 := L.gram_le_gram_evalAt s (ξ ⊞₂ ζ) ξ
  have h3 := L.gram_le_gram_evalAt s (ξ ⊞₂ ζ) ζ
  have h4 := MetricCone.inner_box_left_of_compatible ξ ξ ζ
  have h5 := MetricCone.inner_box_left_of_compatible ζ ξ ζ
  rw [MetricCone.inner_comm (ξ ⊞₂ ζ)] at h2 h3
  rw [MetricCone.inner_self] at h4 h5
  rw [MetricCone.inner_comm ζ ξ] at h5
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, L.norm_evalAt, MetricCone.normOf_box_sq, MetricCone.normOf_box_sq, L.norm_evalAt, L.norm_evalAt]
  linarith

private theorem penalizedEnergy_eq (z : ι → M.F) (ξ : Filtration2 L.S) :
    L.penalizedEnergy ν ϑ z ξ = (𝔼 i, norm2 (z i) ^ 2) / 2 - L.penalizedCorrelation ν ϑ z ξ + norm2 ξ ^ 2 / 2 := by
  simp only [penalizedEnergy, penalizedCorrelation, MetricCone.dist_sq_eq_norm_sq_sub_inner, norm_evalAt, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem isStrictMinimizer_iff {z : ι → M.F} {ξ : Filtration2 L.S} : L.IsStrictMinimizer ν ϑ z ξ ↔ L.totalDegree2 ξ ≠ ∞ ∧
    ∀ ζ, L.totalDegree2 ζ ≠ ∞ → L.penalizedCorrelation ν ϑ z ζ - pairing2 ζ ξ ≤ L.penalizedCorrelation ν ϑ z ξ - norm2 ξ ^ 2 := by
  simp only [IsStrictMinimizer, penalizedEnergy_eq, MetricCone.dist_sq_eq_norm_sq_sub_inner]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem gram_top_eq_first_moment {L : Type*} [CompleteValuedLattice L] (x : Filtration2 L) : pairing2 (Filtration2.indicator2 ⊤) x = x.mean2 := by
  rw [Filtration2.indicator_top, Filtration2.inner_const_left, one_mul]
private theorem interval_integrable_gram_eval_step (s : K) (ξ : Filtration2 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => pairing2 y (Filtration2.indicator2 (L.ev s (ξ.step c)))) volume a b := by
  simp only [MetricCone.inner_comm y]
  exact Filtration2.intervalIntegrable_inner_indicator (L.evalAt s ξ) y a b
omit [Nonempty ι] in
private theorem intervalIntegrable_shiftedStep (z : ι → M.F) (ξ : Filtration2 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.component2 ν z (ξ.step c)) volume a b := by
  simp only [component2, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.interval_integrable_gram_eval_step (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.interval_integrable_gram_eval_step (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem penalizedCorrelation_eq_integral (z : ι → M.F) {ξ : Filtration2 L.S} (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R)
    (h : L.totalDegree2 ξ ≠ ∞) : L.penalizedCorrelation ν ϑ z ξ = -R * L.component2 ν z ⊤ +
      ∫ a in -R..R, (L.component2 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, pairing2 (z i) (L.evalAt (ν i) ξ) = -R * pairing2 (z i) (Filtration2.indicator2 (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, pairing2 (z i) (Filtration2.indicator2 (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.evalAt_bounded_iff (ν i)).2 hξ
    rw [MetricCone.inner_comm (z i) (L.evalAt (ν i) ξ), Filtration2.inner_eq_integral_of_step_bounds hR hi.1 hi.2, L.evalTop2,
      MetricCone.inner_comm (z i) (Filtration2.indicator2 ⊤), gram_top_eq_first_moment]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => MetricCone.inner_comm _ _
  have hIntegralEq : ∫ a in -R..R, L.component2 ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, pairing2 (z i) (Filtration2.indicator2 (L.ev (ν i) (ξ.step a))) := by
    simp only [component2, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.interval_integrable_gram_eval_step (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.intervalIntegrable_shiftedStep z ξ _ _)
      ((integrable_degree_step h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    interval_integral_degree_step hξ h, hIntegralEq]
  simp only [penalizedCorrelation, component2, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem correlation_le_of_bounded (hTheta13 : 0 ≤ ϑ) {z : ι → M.F} {h : Filtration2 L.S}
    (H : ∀ (ζ : Filtration2 L.S) (A : ℝ≥0), IsBoundedBy ζ A → L.totalDegree2 ζ ≠ ∞ → L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 h ζ)
    {ζ : Filtration2 L.S}
    (hζ : L.totalDegree2 ζ ≠ ∞) : L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 h ζ := by
  have hc : Continuous fun x => (𝔼 i, pairing2 (z i) (L.evalAt (ν i) x)) - pairing2 h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (continuous_gram (z i)).comp
      (Filtration2.lipschitz_map _ _ _).continuous).div_const _).sub (continuous_gram h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (Filtration2.tendsto_truncate ζ)) fun A =>
    show _ ≤ ϑ * (L.totalDegree2 ζ).toReal by
      have hA := H (ζ.truncate2 A) A (IsBoundedBy.truncate2 A ζ) (ne_top_of_le_ne_top hζ (filtration_degree_truncate_le A ζ))
      simp only [penalizedCorrelation] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (filtration_degree_truncate_le A ζ)) hTheta13]
  simp only [penalizedCorrelation]
  linarith
theorem exists_strict_minimizer (hν : HasBoundedFibers ν π) (hTheta13 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, IsBoundedBy (z i) R) : ∃ ξ, L.IsStrictMinimizer ν ϑ z ξ ∧ IsBoundedBy ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.exists_supporting_filtration hν hTheta13 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.intervalIntegrable_shiftedStep z h _ _).sub (Filtration2.intervalIntegrable_inner_indicator h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ hTheta13.ne']
  have hfin : L.totalDegree2 h ≠ ∞ := filtration_degree_ne_top hR' (fun a => (heq a).1) hint
  have top : L.component2 ν z ⊤ = h.mean2 := by
    have := (heq (-R)).2
    rwa [hR'.1, L.degree_is_submodular.top, ENNReal.toReal_zero, mul_zero, sub_zero, gram_top_eq_first_moment] at this
  have self : L.penalizedCorrelation ν ϑ z h = norm2 h ^ 2 := by
    rw [L.penalizedCorrelation_eq_integral z hR hR' hfin, ← MetricCone.inner_self, Filtration2.inner_eq_integral_of_step_bounds hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.isStrictMinimizer_iff.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, MetricCone.inner_comm]
  refine L.correlation_le_of_bounded hTheta13.le (fun ζ A hA hfA => ?_) hζ
  rw [L.penalizedCorrelation_eq_integral z A.coe_nonneg hA hfA, MetricCone.inner_comm,
    Filtration2.inner_eq_integral_of_step_bounds A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.intervalIntegrable_shiftedStep z ζ _ _).sub
      ((integrable_degree_step hfA).intervalIntegrable.const_mul ϑ))
    (Filtration2.intervalIntegrable_inner_indicator ζ h _ _) ?_)
  filter_upwards [degree_step_ne_top_ae hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ compositeMap : Filtration2 L.S}

theorem IsStrictMinimizer.correlation_eq_norm_sq (h : L.IsStrictMinimizer ν ϑ z ξ) : L.penalizedCorrelation ν ϑ z ξ = norm2 ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.isStrictMinimizer_iff.1 h
  have h0 := H 0 (by simp [totalDegree_zero2])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [totalDegree_smul, ENNReal.mul_eq_top, hf])
  simp only [penalizedCorrelation, evalAt_zero, evalAt_smul, totalDegree_zero2, totalDegree_smul, MetricCone.inner_zero_right2, MetricCone.gram_zero_left4,
    MetricCone.inner_smul_right2, MetricCone.inner_smul_left2, MetricCone.inner_self, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem IsStrictMinimizer.correlation_le_gram (h : L.IsStrictMinimizer ν ϑ z ξ) {ζ : Filtration2 L.S} (hζ : L.totalDegree2 ζ ≠ ∞) :
    L.penalizedCorrelation ν ϑ z ζ ≤ pairing2 ζ ξ := by
  have H := (L.isStrictMinimizer_iff.1 h).2 ζ hζ
  rw [h.correlation_eq_norm_sq] at H
  linarith
theorem IsStrictMinimizer.energy_le_mean_norm_sq (h : L.IsStrictMinimizer ν ϑ z ξ) : L.penalizedEnergy ν ϑ z ξ ≤ (𝔼 i, norm2 (z i) ^ 2) / 2 := by
  rw [L.penalizedEnergy_eq z ξ, h.correlation_eq_norm_sq]
  linarith [sq_nonneg (norm2 ξ)]
theorem IsStrictMinimizer.distBound2 (h : L.IsStrictMinimizer ν ϑ z ξ) (h' : L.IsStrictMinimizer ν ϑ z' compositeMap) :
    dist ξ compositeMap ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.correlation_le_gram h'.1
  have e2 := h.correlation_eq_norm_sq
  have hProp := h'.correlation_le_gram h.1
  have hCorrEq := h'.correlation_eq_norm_sq
  simp only [penalizedCorrelation] at e1 e2 hProp hCorrEq
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (MetricCone.inner_four_point_le (z i) (z' i) (L.evalAt (ν i) ξ) (L.evalAt (ν i) compositeMap)).trans
      (mul_le_mul_of_nonneg_left (L.dist_evalAt_le (ν i) ξ compositeMap) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := MetricCone.dist_sq_eq_norm_sq_sub_inner ξ compositeMap
  rw [MetricCone.inner_comm compositeMap ξ] at e1
  have key : dist ξ compositeMap ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ compositeMap := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ compositeMap).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem dist_mapFiltration (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M) (φ.app Unit A) = FiniteRankModel.size2 A)
    (x y : M.F) : dist (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) = dist x y := by
  exact (FiniteRankModel.isometry_isoTransfer φ hφ).dist_eq x y
private theorem exists_lifted_endomorphism (L : EvaluationTransfer M hM) (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ.app ι A) = FiniteRankModel.size2 A) :
    ∃ Ψ : Filtration2 L.S → Filtration2 L.S, Isometry Ψ ∧
      (∀ ζ s, L.evalAt s (Ψ ζ) = FiniteRankModel.mapFiltration φ (hφ Unit) (L.evalAt s ζ)) ∧
      (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧ ∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R := by
  obtain ⟨ψ, hValid, hEval, hThirdJoint⟩ := L.push φ hφ
  refine ⟨Filtration2.map2 ⟨ψ, OrderHomClass.mono ψ⟩ hValid (map_top ψ),
    Filtration2.isometry_map _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => hThirdJoint (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact Filtration2.ext (funext fun a => hEval s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem lifted_endomorphisms_compatible (L : EvaluationTransfer M hM) (φ φ' : M.toSubmoduleModel.Hom M.toSubmoduleModel)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ.app ι A) = FiniteRankModel.size2 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := M) (φ'.app ι A) = FiniteRankModel.size2 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : Filtration2 L.S → Filtration2 L.S, Isometry Ψ ∧
      (∀ ζ s, L.evalAt s (Ψ ζ) = FiniteRankModel.mapFiltration φ (hφ Unit) (L.evalAt s ζ)) ∧
      (∀ ζ, L.totalDegree2 (Ψ ζ) ≤ L.totalDegree2 ζ) ∧ (∀ ζ R, IsBoundedBy ζ R → IsBoundedBy (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : Filtration2 L.S),
        0 ≤ ϑ →
        L.IsStrictMinimizer ν ϑ z ζ → L.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, hLift⟩ := L.exists_lifted_endomorphism φ hφ
  obtain ⟨auxMap, -, hLiftEval, hLiftCompat, -⟩ := L.exists_lifted_endomorphism φ' hφ'
  refine ⟨Ψ, iso, ev, dg, hLift, fun {ι} _ _ ν ϑ z ζ ζ' hTheta13 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (FiniteRankModel.mapFiltration φ' (hφ' Unit) y) = dist (FiniteRankModel.mapFiltration φ (hφ Unit) x) y :=
    fun x y => by
      rw [← dist_mapFiltration φ' (hφ' Unit) (FiniteRankModel.mapFiltration φ (hφ Unit) x), show FiniteRankModel.mapFiltration φ' (hφ' Unit)
        (FiniteRankModel.mapFiltration φ (hφ Unit) x) = x from Filtration2.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (hLiftCompat ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.penalizedEnergy ν ϑ z (auxMap ζ') ≤ L.penalizedEnergy ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) ζ' := by
    simp only [penalizedEnergy, hLiftEval, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (hLiftCompat ζ')) hTheta13)
  have h4 : L.penalizedEnergy ν ϑ (fun i => FiniteRankModel.mapFiltration φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.penalizedEnergy ν ϑ z ζ := by
    simp only [penalizedEnergy, ev, dist_mapFiltration]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) hTheta13)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (auxMap ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end EvaluationTransfer

end AuxiliaryTheory.PrimeCoordinates
