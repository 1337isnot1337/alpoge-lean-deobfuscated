/- Reading edition
Bounds transferCost sums by L.dg defect. For HasBoundedFibers ν π, R ≥ 0, ϑ > 0, 2Rπ
≤ ϑ, and R-bounded z, gives an R-bounded supporting filtration for penalizedAverage.
-/

module

public import P.PrimeCoordinates.S.SubmodularFunctionalsOnFiltrations
public import P.PrimeCoordinates.V.ValuationLipschitzFiltrationBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2 ValuedLattice

variable {K : Type}

theorem HasBoundedFibers.expect_le_mul_of_sum_le {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : HasBoundedFibers ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace EvaluationTransfer
variable [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)

theorem degree_is_submodular : LowerSemiSubmodular L.dg where
  bot := by rw [← map_bot L.constantLift, L.dg_constantLift_eq_zero]
  top := by rw [← TopHomClass.map_top L.constantLift, L.dg_constantLift_eq_zero]
  sub x y := by simpa using L.drop x y ∅
  hLowerSemicont := L.dg_le_of_tendsto

theorem eval_bot (s : K) : L.ev s ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos2 (by rw [L.val_apply2, CompleteValuedLattice.val_bot])

def transferCost (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem transfer_cost_nonneg (s : K) (x y : L.S) : 0 ≤ L.transferCost s x y := by
  rw [transferCost, ← L.val_apply2 s, sub_nonneg]
  exact ValuedLattice.val_mono ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem dg_sup_inf_ne_top {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.degree_is_submodular.sub x y))

variable {L} in
theorem sum_transfer_cost_le_degree_defect {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.transferCost s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := dg_sup_inf_ne_top hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← transferCost.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.transfer_cost_nonneg s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.transfer_cost_nonneg s x y)] at h
  linarith

section Preliminaries
variable {L} {ξ : Filtration2 L.S} {R : ℝ}

theorem degree_step_ne_top_ae (h : L.totalDegree2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.degree_is_submodular.measurable_comp_step ξ) h).mono fun _ h => h.ne

theorem integrable_degree_step (h : L.totalDegree2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.degree_is_submodular.measurable_comp_step ξ).aemeasurable h

private theorem degree_step_support_subset (hξ : IsBoundedBy ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.step_eq_top_of_le_neg h, L.degree_is_submodular.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.degree_is_submodular.bot, ENNReal.toReal_zero]

theorem interval_integral_degree_step (hξ : IsBoundedBy ξ R) (h : L.totalDegree2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.totalDegree2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (degree_step_support_subset hξ),
    integral_toReal (L.degree_is_submodular.measurable_comp_step ξ).aemeasurable ((degree_step_ne_top_ae h).mono fun _ h => h.lt_top), totalDegree2]

theorem filtration_degree_ne_top (hξ : IsBoundedBy ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.totalDegree2 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (degree_step_support_subset hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [totalDegree2, ← e]
  exact ENNReal.ofReal_ne_top

theorem filtration_degree_truncate_le (A : ℝ≥0) (ξ : Filtration2 L.S) : L.totalDegree2 (ξ.truncate2 A) ≤ L.totalDegree2 ξ := by
  refine lintegral_mono fun a => ?_
  rw [step_truncate]
  split_ifs
  exacts [L.degree_is_submodular.top.le.trans zero_le, le_rfl, L.degree_is_submodular.bot.le.trans zero_le]

end Preliminaries

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def averagePairing (x : L.S) : ℝ := 𝔼 i, pairing2 (z i) (indicator2 (L.ev (ν i) x))

def penalizedAverage (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.averagePairing ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem average_pairing_bounded (hR : 0 ≤ R) (hz : ∀ i, IsBoundedBy (z i) R) : ValuationLipschitz R (L.averagePairing ν z) where
  bot := by simp only [averagePairing, L.eval_bot, ((hz _).valuationLipschitz_pairing_indicator hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [averagePairing, averagePairing, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.val_apply2] using ((hz i).valuationLipschitz_pairing_indicator hR).abs_le ((L.ev (ν i)).mono h)

private theorem pairing_le_sup_inf_add_transfer_cost {y : M.F} (hR : 0 ≤ R) (hy : IsBoundedBy y R) (s : K) (x x' : L.S) :
    pairing2 y (indicator2 (L.ev s x)) + pairing2 y (indicator2 (L.ev s x')) ≤
      pairing2 y (indicator2 (L.ev s (x ⊔ x'))) + pairing2 y (indicator2 (L.ev s (x ⊓ x'))) + 2 * R * L.transferCost s x x' := by
  have h₁ := inner_indicator_supermodular y (L.ev s x) (L.ev s x')
  simp only [inner_comm _ y] at h₁
  have h₂ := (abs_le.1 ((hy.valuationLipschitz_pairing_indicator hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.valuationLipschitz_pairing_indicator hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.transferCost s x x' := by
    have m₁ := ValuedLattice.val_sup_add_val_inf2 x x'
    have m₂ := ValuedLattice.val_sup_add_val_inf2 (L.ev s x) (L.ev s x')
    rw [L.val_apply2, L.val_apply2] at m₂
    rw [transferCost, L.val_apply2]
    linarith
  rw [e] at h₂
  rw [L.val_apply2, ← transferCost] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem penalized_average_of_finite_degree {x : L.S} (h : L.dg x ≠ ∞) :
    L.penalizedAverage ν ϑ z x = (L.averagePairing ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem penalized_average_top : L.penalizedAverage ν ϑ z ⊤ = L.averagePairing ν z ⊤ := by
  rw [L.penalized_average_of_finite_degree (by simp [L.degree_is_submodular.top]), L.degree_is_submodular.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem penalized_average_le_truncated (hTheta13 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.penalizedAverage ν ϑ z x ≤ (L.averagePairing ν z x - ϑ * (lipschitzEnvelope L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [penalizedAverage, ite_eq_left h]; exact bot_le
  · rw [L.penalized_average_of_finite_degree h, EReal.coe_le_coe_iff]
    gcongr
    exact lipschitzEnvelope_le _ N x

omit [Nonempty ι] in
theorem penalized_average_le_average (hTheta13 : 0 ≤ ϑ) (x : L.S) : L.penalizedAverage ν ϑ z x ≤ L.averagePairing ν z x :=
  (L.penalized_average_le_truncated hTheta13 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hTheta13 ENNReal.toReal_nonneg)))

private theorem penalized_average_supermodular (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, IsBoundedBy (z i) R)
    (x y : L.S) : L.penalizedAverage ν ϑ z x + L.penalizedAverage ν ϑ z y ≤ L.penalizedAverage ν ϑ z (x ⊔ y) + L.penalizedAverage ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [penalizedAverage, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, penalizedAverage, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := dg_sup_inf_ne_top hx hy
  rw [L.penalized_average_of_finite_degree hx, L.penalized_average_of_finite_degree hy, L.penalized_average_of_finite_degree h₁, L.penalized_average_of_finite_degree h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hAvgSupermodBound : L.averagePairing ν z x + L.averagePairing ν z y ≤
      L.averagePairing ν z (x ⊔ y) + L.averagePairing ν z (x ⊓ y) + 2 * R * 𝔼 i, L.transferCost (ν i) x y := by
    simp only [averagePairing, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.pairing_le_sup_inf_add_transfer_cost hR (hz i) (ν i) x y
  have mean := hν.expect_le_mul_of_sum_le (fun s => L.transfer_cost_nonneg s x y) (sum_transfer_cost_le_degree_defect hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_transfer_cost_le_degree_defect hx hy ∅)
  linarith

private theorem penalized_average_upper_semicontinuous (hTheta13 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, IsBoundedBy (z i) R) :
    @UpperSemicontinuous L.S _ (ValuedLattice.toMetricSpace2 (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.penalizedAverage ν ϑ z) := by
  let := ValuedLattice.toMetricSpace2 (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.averagePairing ν z x - ϑ * (lipschitzEnvelope L.dg N x).toReal < r := by
    by_contra! hN
    have hDgLeOfReal : L.dg x ≤ ENNReal.ofReal ((L.averagePairing ν z x - r) / ϑ) := by
      rw [← L.degree_is_submodular.iSup_lipschitzEnvelope_eq]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.degree_is_submodular.lipschitzEnvelope_ne_top N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hTheta13).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.averagePairing ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg hTheta13.le (ENNReal.toReal_nonneg (a := lipschitzEnvelope L.dg 0 x))]) hTheta13.le
    rw [L.penalized_average_of_finite_degree (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDgLeOfReal), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ hTheta13).1 (ENNReal.toReal_le_of_le_ofReal pos hDgLeOfReal)
    linarith
  have c₁ : Continuous (L.averagePairing ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.average_pairing_bounded ν hR hz).abs_sub_le_mul_dist x y).continuous
  have c₂ : Continuous fun x => (lipschitzEnvelope L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.degree_is_submodular.lipschitzEnvelope_lipschitzSubmodular N).distBound2 x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.penalized_average_le_truncated hTheta13.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem weighted_sum_ereal_le_real {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_supporting_filtration (hν : HasBoundedFibers ν π) (hTheta13 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, IsBoundedBy (z i) R) :
    ∃ h : Filtration2 L.S, IsBoundedBy h R ∧
      (∀ x, L.dg x ≠ ∞ → L.averagePairing ν z x - ϑ * (L.dg x).toReal ≤ pairing2 (indicator2 x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.averagePairing ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = pairing2 (indicator2 (h.step a)) h := by
  have hAvgLip := L.average_pairing_bounded ν hR hz
  obtain ⟨h, hle, heq⟩ := exists_supportingFiltration (L.penalizedAverage ν ϑ z)
    (by rw [L.penalized_average_of_finite_degree (by simp [L.degree_is_submodular.bot])]; simp [hAvgLip.bot, L.degree_is_submodular.bot])
    (by rw [L.penalized_average_top]; exact EReal.coe_ne_bot _)
    (fun x => ((L.penalized_average_le_average hTheta13.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.penalized_average_supermodular hν hR hπ hz) (L.penalized_average_upper_semicontinuous hTheta13 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (hAvgLip.bound hR L.massOne hS w c x hx))
      rw [L.penalized_average_top, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact weighted_sum_ereal_le_real _ w fun i => L.penalized_average_le_average hTheta13.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [penalizedAverage, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, hAvgLip.bounded_of_step_gram_bounds ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.penalized_average_top, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.penalized_average_le_average (ν := ν) (z := z) hTheta13.le (h.step a)
  · simpa only [L.penalized_average_of_finite_degree hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.penalized_average_of_finite_degree (fin a), EReal.coe_eq_coe_iff] using heq a

end EvaluationTransfer

end AuxiliaryTheory.PrimeCoordinates
