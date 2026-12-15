/- Reading edition
Proves the degree on a valued lattice is submodular, bounds summed transfer costs, and
builds a bounded filtration realizing a degree-penalized average of pairings by
supermodularity and upper semicontinuity.
-/

module

public import P.PrimeCoordinates.L.LipschitzSubmodularIntegrals
public import P.PrimeCoordinates.V.ValuationLipschitzBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2 ValuedLattice

variable {K : Type}

theorem HasBoundedFibers.expect_le_mul_of_sum_le {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : HasBoundedFibers ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace EvaluationTransfer
variable [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)

theorem degree_is_submodular : LowerSemiSubmodular L.dg where
  bot := by rw [← map_bot L.constantLift, L.energy_basic_eq_zero]
  top := by rw [← TopHomClass.map_top L.constantLift, L.energy_basic_eq_zero]
  sub x y := by simpa using L.drop x y ∅
  hLowerSemicont2 := L.energy_le_of_tendsto

theorem eval_bot (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.constantLift, L.evalConstantLift]

def transferCost (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem transfer_cost_nonneg (s : K) (x y : L.S) : 0 ≤ L.transferCost s x y := by
  rw [transferCost, sub_nonneg, ← L.val_apply2 s (x ⊓ y)]
  exact ValuedLattice.val_mono (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem dg_sup_inf_ne_top {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem sum_transfer_cost_le_degree_defect {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.transferCost s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := dg_sup_inf_ne_top hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.transferCost s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.transfer_cost_nonneg _ x y)] at h
  linarith

section Preliminaries
variable {L} {ξ : Filtration2 L.S} {R : ℝ}

theorem degree_step_ne_top_ae (h : L.totalDegree2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((degree_is_submodular L).measurable_comp_step ξ) h).mono fun _ h => h.ne

theorem integrable_degree_step (h : L.totalDegree2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((degree_is_submodular L).measurable_comp_step ξ).aemeasurable h

private theorem degree_step_support_subset (hξ : IsBoundedBy ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.step_eq_top_of_le_neg h, (degree_is_submodular L).top]
  · simp [hξ.2 a h, (degree_is_submodular L).bot]

theorem interval_integral_degree_step (hξ : IsBoundedBy ξ R) (h : L.totalDegree2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.totalDegree2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (degree_step_support_subset hξ), totalDegree2,
    integral_toReal ((degree_is_submodular L).measurable_comp_step ξ).aemeasurable
      ((degree_step_ne_top_ae h).mono fun _ h => h.lt_top)]

theorem filtration_degree_ne_top (hξ : IsBoundedBy ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.totalDegree2 ξ ≠ ∞ := by
  have e : L.totalDegree2 ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (degree_step_support_subset hξ)).1
    int.1).lintegral_lt_top.ne

theorem filtration_degree_truncate_le (A : ℝ≥0) (ξ : Filtration2 L.S) : L.totalDegree2 (ξ.truncate2 A) ≤ L.totalDegree2 ξ :=
  lintegral_mono fun a => by
    rw [step_truncate]
    split_ifs <;> simp [(degree_is_submodular L).top, (degree_is_submodular L).bot]

end Preliminaries

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def component2 (x : L.S) : ℝ := 𝔼 i, pairing2 (z i) (indicator2 (L.ev (ν i) x))

def penalizedAverage (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.component2 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem average_pairing_bounded (hR : 0 ≤ R) (hz : ∀ i, IsBoundedBy (z i) R) : ValuationLipschitz R (L.component2 ν z) where
  bot := by
    have h0 : ∀ i, pairing2 (z i) (indicator2 (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).jetGramDiff hR).bot
    simp [component2, L.eval_bot, h0]
  abs_le {V W} h := by
    have b : ∀ i, |pairing2 (z i) (indicator2 (L.ev (ν i) W)) - pairing2 (z i) (indicator2 (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.val_apply2] using ((hz i).jetGramDiff hR).abs_le ((L.ev (ν i)).monotone h)
    rw [component2, component2, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem pairing_le_sup_inf_add_transfer_cost {y : M.F} (hR : 0 ≤ R) (hy : IsBoundedBy y R) (s : K) (x x' : L.S) :
    pairing2 y (indicator2 (L.ev s x)) + pairing2 y (indicator2 (L.ev s x')) ≤
      pairing2 y (indicator2 (L.ev s (x ⊔ x'))) + pairing2 y (indicator2 (L.ev s (x ⊓ x'))) + 2 * R * L.transferCost s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => intervalIntegrable_val_step_inf y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => val_inf_add_le_val_inf_sup (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : pairing2 y (indicator2 a) + pairing2 y (indicator2 b) ≤ pairing2 y (indicator2 (a ⊔ b)) + pairing2 y (indicator2 (a ⊓ b)) := by
    simp only [hy.inner_indicator_add_eq_step_sum hR]
    nlinarith [ValuedLattice.val_sup_add_val_inf2 a b]
  have h₁ := (abs_le.1 ((hy.jetGramDiff hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.jetGramDiff hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.transferCost s x x' := by
    rw [transferCost, L.val_apply2]
    linarith [ValuedLattice.val_sup_add_val_inf2 a b, ValuedLattice.val_sup_add_val_inf2 x x', L.val_apply2 s x, L.val_apply2 s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.transferCost s x x' := by rw [transferCost, L.val_apply2]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem penalized_average_of_finite_degree {x : L.S} (h : L.dg x ≠ ∞) :
    L.penalizedAverage ν ϑ z x = (L.component2 ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [penalizedAverage, h]

omit [Nonempty ι] in
theorem penalized_average_top : L.penalizedAverage ν ϑ z ⊤ = L.component2 ν z ⊤ := by
  simp [penalizedAverage, (degree_is_submodular L).top]

omit [Nonempty ι] in
theorem penalized_average_le_average (hTheta13 : 0 ≤ ϑ) (x : L.S) : L.penalizedAverage ν ϑ z x ≤ L.component2 ν z x := by
  unfold penalizedAverage
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hTheta13 ENNReal.toReal_nonneg))

private theorem penalized_average_supermodular (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, IsBoundedBy (z i) R) (x y : L.S) :
    L.penalizedAverage ν ϑ z x + L.penalizedAverage ν ϑ z y ≤ L.penalizedAverage ν ϑ z (x ⊔ y) + L.penalizedAverage ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [penalizedAverage, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [penalizedAverage, hy]
  obtain ⟨h₁, h₂⟩ := dg_sup_inf_ne_top hx hy
  rw [L.penalized_average_of_finite_degree hx, L.penalized_average_of_finite_degree hy, L.penalized_average_of_finite_degree h₁, L.penalized_average_of_finite_degree h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.component2 ν z x + L.component2 ν z y ≤
      L.component2 ν z (x ⊔ y) + L.component2 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.transferCost (ν i) x y := by
    simp only [component2, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.pairing_le_sup_inf_add_transfer_cost hR (hz i) (ν i) x y
  have hD := hν.expect_le_mul_of_sum_le (f := fun s => L.transferCost s x y) (L.transfer_cost_nonneg · x y) (sum_transfer_cost_le_degree_defect hx hy)
  have h0 := sum_transfer_cost_le_degree_defect hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem penalized_average_upper_semicontinuous (hTheta13 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, IsBoundedBy (z i) R) :
    @UpperSemicontinuous L.S _ (ValuedLattice.metricSpace2 (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.penalizedAverage ν ϑ z) := by
  let _ := ValuedLattice.metricSpace2 (L := L.S)
  have e : L.penalizedAverage ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.component2 ν z x - ϑ * (lipschitzEnvelope L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold penalizedAverage
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (lipschitzEnvelope_le _ N x)) hTheta13.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.component2 ν z x - t) / ϑ < (lipschitzEnvelope L.dg N x).toReal := by
      rcases lt_or_ge ((L.component2 ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.component2 ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.penalized_average_of_finite_degree h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ hTheta13]
        linarith
      rw [← (degree_is_submodular L).iSup_lipschitzEnvelope_eq x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((degree_is_submodular L).lipschitzEnvelope_ne_top N x)).1 hN⟩
    rw [div_lt_iff₀ hTheta13] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg hTheta13.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.average_pairing_bounded ν hR hz).abs_sub_le_mul_dist x y
  have b := ((degree_is_submodular L).lipschitzEnvelope_lipschitzSubmodular N).distBound2 x y
  have c := ((degree_is_submodular L).lipschitzEnvelope_lipschitzSubmodular N).distBound2 y x
  rw [valDist_comm] at c
  change |_ - _| ≤ (R + ϑ * N) * dist2 x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b hTheta13.le, mul_le_mul_of_nonneg_left c hTheta13.le]

private theorem weighted_sum_ereal_le_real {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_supporting_filtration (hν : HasBoundedFibers ν π) (hTheta13 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, IsBoundedBy (z i) R) :
    ∃ h : Filtration2 L.S, IsBoundedBy h R ∧
      (∀ x, L.dg x ≠ ∞ → L.component2 ν z x - ϑ * (L.dg x).toReal ≤ pairing2 (indicator2 x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.component2 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = pairing2 (indicator2 (h.step a)) h := by
  have hg := L.average_pairing_bounded ν hR hz
  have hb : L.penalizedAverage ν ϑ z ⊥ = 0 := by simp [penalizedAverage, (degree_is_submodular L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := exists_supportingFiltration (L.penalizedAverage ν ϑ z) hb (by rw [L.penalized_average_top]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.penalized_average_le_average hTheta13.le a))
    (L.penalized_average_supermodular hν hR hπ hz) (L.penalized_average_upper_semicontinuous hTheta13 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (weighted_sum_ereal_le_real _ w fun i => L.penalized_average_le_average hTheta13.le (S i))
        le_rfl).trans ?_
      rw [L.penalized_average_top, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.valueEqOne hS w c x hx
  refine ⟨h, hg.bounded_of_step_gram_bounds ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.penalized_average_top] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.penalized_average_le_average hTheta13.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.penalized_average_of_finite_degree hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [penalizedAverage, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.penalized_average_of_finite_degree  hd).symm.trans (heq a))⟩

end EvaluationTransfer

end AuxiliaryTheory.PrimeCoordinates
