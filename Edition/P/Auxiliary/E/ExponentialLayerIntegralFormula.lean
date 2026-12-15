/- Reading edition
Combines exponential integral estimates with relative dimension identities and finite
approximation to recover a submodule’s relative dimension from an antitone function.
-/

module

public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionRankIntegral

section real
variable {f : ℝ → ℝ} {a : ℝ}

theorem integral_mul_exp_linear (a p q : ℝ) :
    ∫ β in p..q, a * Real.exp (a * β) = Real.exp (a * q) - Real.exp (a * p) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun β => Real.exp (a * β)) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp

theorem intervalIntegrable_exp_mul_antitone (hf : Antitone f) (a p q : ℝ) :
    IntervalIntegrable (fun β => a * Real.exp (a * β) * f β) volume p q :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)

theorem right_endpoint_le_exp_integral (hf : Antitone f) (ha : 0 < a) {p q : ℝ} (h : p ≤ q) :
    (Real.exp (a * q) - Real.exp (a * p)) * f q ≤ ∫ β in p..q, a * Real.exp (a * β) * f β := by
  rw [← integral_mul_exp_linear, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_exp_mul_antitone hf a p q) fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ.2) (by positivity)

theorem exp_integral_le_left_endpoint (hf : Antitone f) (ha : 0 < a) {p q : ℝ} (h : p ≤ q) :
    ∫ β in p..q, a * Real.exp (a * β) * f β ≤ (Real.exp (a * q) - Real.exp (a * p)) * f p := by
  rw [← integral_mul_exp_linear, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (intervalIntegrable_exp_mul_antitone hf a p q)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ.1) (by positivity)

theorem exp_mul_le_integral_Iic (hf : Antitone f) (ha : 0 < a) (hi : Integrable fun β => a * Real.exp (a * β) * f β)
    (q : ℝ) : Real.exp (a * q) * f q ≤ ∫ β in Iic q, a * Real.exp (a * β) * f β := by
  have e : ∫ β in Iic q, a * Real.exp (a * β) * f q = Real.exp (a * q) * f q := by
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Iic ha]
    field_simp
  rw [← e]
  refine setIntegral_mono_on (((integrableOn_exp_mul_Iic ha q).const_mul a).mul_const _) hi.integrableOn
    measurableSet_Iic fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ) (by positivity)
end real

variable {M : StrictMeasuredSystem.{0} ℚ} {σ : Type} [Fintype σ]

structure ExponentialLayerData (K : M.toSubmoduleModel.Sub σ) (S : ℝ → ℝ → M.toSubmoduleModel.Sub σ) (P : ℝ → M.toSubmoduleModel.Sub σ) (f : ℝ → ℝ) : Prop where
  bot_le : ∀ β c, K ≤ S β c
  mono : ∀ {β β' c c'}, β' ≤ β → c ≤ c' → S β c ≤ S β' c'
  hMono5 : Monotone P
  le : ∀ β c, S β c ≤ P c
  anti : Antitone f
  nonneg : ∀ β, 0 ≤ f β
  rel : ∀ β c, M.rel (S β c) K = ENNReal.ofReal (Real.exp c * f β)
  pure : ∀ β {c c'}, c' ≤ c → M.rel (S β c) (P c') = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β)

namespace ExponentialLayerData
variable {K : M.toSubmoduleModel.Sub σ} {S : ℝ → ℝ → M.toSubmoduleModel.Sub σ} {P : ℝ → M.toSubmoduleModel.Sub σ} {f : ℝ → ℝ} (h : ExponentialLayerData K S P f)
  {a : ℝ}
include h

theorem rel_same_layer (β : ℝ) {c c' : ℝ} (hc : c' ≤ c) :
    M.rel (S β c) (S β c') = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β) := by
  have e := M.rel_add (h.bot_le β c') (h.mono (le_refl β) hc)
  have h₀ := h.nonneg β
  have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
  rw [h.rel, h.rel, show Real.exp c * f β = (Real.exp c - Real.exp c') * f β + Real.exp c' * f β by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)] at e
  exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e).symm

theorem rel_sup_right {T : M.toSubmoduleModel.Sub σ} {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c' ≤ c) (h₁ : S β' c' ≤ T)
    (h₂ : T ≤ P c') :
    M.rel (T ⊔ S β c) K = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β) + M.rel T K := by
  rw [M.rel_add ((h.bot_le _ _).trans h₁) le_sup_left, M.rel_sup_left_comm]
  congr 1
  exact le_antisymm ((M.rel_anti_right _ ((h.mono hβ le_rfl).trans h₁)).trans (h.rel_same_layer β hc).le)
    ((h.pure β hc).ge.trans (M.rel_anti_right _ h₂))

theorem exists_submodule_ge_scaled_integral (ha : 0 < a) {V : M.toSubmoduleModel.Sub σ} (hV : ∀ β, S β (a * β) ≤ V) (p : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) : ∃ T, S (p + n * δ - δ) (a * (p + n * δ - δ)) ≤ T ∧ T ≤ P (a * (p + n * δ - δ)) ∧ T ≤ V ∧
      ENNReal.ofReal (Real.exp (-(a * δ)) * ∫ β in p..p + n * δ, a * Real.exp (a * β) * f β) ≤ M.rel T K := by
  induction n with
  | zero => exact ⟨_, le_rfl, h.le _ _, hV _, by simp⟩
  | succ n ih =>
    obtain ⟨T, h₁, h₂, h₃, h₄⟩ := ih
    set q := p + n * δ with hq
    have e : p + (n + 1 : ℕ) * δ = q + δ := by push_cast; ring
    have hc : a * (q - δ) ≤ a * q := mul_le_mul_of_nonneg_left (sub_le_self _ hδ) ha.le
    rw [e, add_sub_cancel_right]
    refine ⟨T ⊔ S q (a * q), le_sup_right, sup_le (h₂.trans (h.hMono5 hc)) (h.le _ _), sup_le h₃ (hV _), ?_⟩
    rw [h.rel_sup_right (sub_le_self _ hδ) hc h₁ h₂, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_mul_antitone h.anti a p q) (intervalIntegrable_exp_mul_antitone h.anti a q (q + δ)), mul_add, add_comm]
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) h₄)
    refine (mul_le_mul_of_nonneg_left (exp_integral_le_left_endpoint h.anti ha (le_add_of_nonneg_right hδ))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring

theorem integrable_and_integral_le_of_nonneg {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ} (hWitness : 0 ≤ v)
    (hrel : M.rel V K = ENNReal.ofReal v) {p q : ℝ} (hpq : p ≤ q) :
    ∫ β in p..q, a * Real.exp (a * β) * f β ≤ v := by
  have lim : Tendsto (fun n : ℕ => Real.exp (-(a * ((q - p) / n))) * ∫ β in p..q, a * Real.exp (a * β) * f β)
      atTop (𝓝 (Real.exp (-(a * 0)) * ∫ β in p..q, a * Real.exp (a * β) * f β)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (q - p)).const_mul a).neg.rexp.mul_const _
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at lim
  refine le_of_tendsto lim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨T, -, -, h₃, h₄⟩ := h.exists_submodule_ge_scaled_integral ha hV p (div_nonneg (sub_nonneg.2 hpq) hn'.le) n
  rw [mul_div_cancel₀ _ hn'.ne', add_sub_cancel] at h₄
  exact (ENNReal.ofReal_le_ofReal_iff hWitness).1 (hrel ▸ h₄.trans (M.rel_mono_left h₃ K))

theorem integrable_and_integral_le_rel {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ} (hWitness : 0 ≤ v)
    (hrel : M.rel V K = ENNReal.ofReal v) : (Integrable fun β => a * Real.exp (a * β) * f β) ∧
      ∫ β, a * Real.exp (a * β) * f β ≤ v := by
  have pos : ∀ β, 0 ≤ a * Real.exp (a * β) * f β := fun β => mul_nonneg (by positivity) (h.nonneg β)
  have bound : ∀ᶠ R : ℝ in atTop, ∫ β in -R..R, a * Real.exp (a * β) * f β ≤ v :=
    (eventually_ge_atTop 0).mono fun R hR => h.integrable_and_integral_le_of_nonneg ha hV hWitness hrel (by linarith)
  have hi : Integrable fun β => a * Real.exp (a * β) * f β := by
    refine integrable_of_intervalIntegral_norm_bounded v (fun R : ℝ => (intervalIntegrable_exp_mul_antitone h.anti a (-R) R).1)
      tendsto_neg_atTop_atBot tendsto_id ?_
    simpa only [Real.norm_of_nonneg (pos _), id] using bound
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) bound⟩

theorem rel_sup_le_integral_Iic (ha : 0 < a) (hi : Integrable fun β => a * Real.exp (a * β) * f β) (B : Finset ℝ) :
    ∀ b, (∀ β ∈ B, β ≤ b) → M.rel ((B.sup fun β => S β (a * β)) ⊔ S b (a * b)) K ≤
      ENNReal.ofReal (∫ β in Iic b, a * Real.exp (a * β) * f β) := by
  have pos : ∀ β, 0 ≤ a * Real.exp (a * β) * f β := fun β => mul_nonneg (by positivity) (h.nonneg β)
  induction B using Finset.induction_on_max with
  | empty =>
    intro b _
    rw [Finset.sup_empty, bot_sup_eq, h.rel]
    exact ENNReal.ofReal_le_ofReal (exp_mul_le_integral_Iic h.anti ha hi b)
  | insert b' B hB ih =>
    intro b hb
    have hb' : b' ≤ b := hb b' (Finset.mem_insert_self _ _)
    have low : (B.sup fun β => S β (a * β)) ⊔ S b' (a * b') ≤ P (a * b') :=
      sup_le (Finset.sup_le fun β hβ => (h.le _ _).trans
        (h.hMono5 (mul_le_mul_of_nonneg_left (hB β hβ).le ha.le))) (h.le _ _)
    rw [Finset.sup_insert, sup_comm (S b' _), h.rel_sup_right hb' (mul_le_mul_of_nonneg_left hb' ha.le) le_sup_right low,
      ← sub_add_cancel (∫ β in Iic b, a * Real.exp (a * β) * f β) (∫ β in Iic b', a * Real.exp (a * β) * f β),
      intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg hb' fun β _ => pos β) (integral_nonneg pos)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (right_endpoint_le_exp_integral h.anti ha hb')) (ih b' fun β hβ => (hB β hβ).le)

theorem rel_sup_le (ha : 0 < a) (hi : Integrable fun β => a * Real.exp (a * β) * f β) (B : Finset ℝ) :
    M.rel ((B.sup fun β => S β (a * β)) ⊔ K) K ≤ ENNReal.ofReal (∫ β, a * Real.exp (a * β) * f β) := by
  obtain ⟨b, hb⟩ := B.bddAbove
  refine (M.rel_mono_left (sup_le_sup_left (h.bot_le b (a * b)) _) K).trans
    ((h.rel_sup_le_integral_Iic ha hi B b hb).trans (ENNReal.ofReal_le_ofReal ?_))
  exact setIntegral_le_integral hi (.of_forall fun β => mul_nonneg (by positivity) (h.nonneg β))

theorem rel_eq_integral_of_finite_approx {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ} (hWitness : 0 ≤ v)
    (hrel : M.rel V K = ENNReal.ofReal v)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B : Finset ℝ, M.rel V ((B.sup fun β => S β (a * β)) ⊔ K) ≤ ε) :
    (Integrable fun β => a * Real.exp (a * β) * f β) ∧ v = ∫ β, a * Real.exp (a * β) * f β := by
  obtain ⟨hi, hle⟩ := h.integrable_and_integral_le_rel ha hV hWitness hrel
  refine ⟨hi, le_antisymm ?_ hle⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun β => mul_nonneg (by positivity) (h.nonneg β)), ← hrel]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
  rw [add_comm]
  exact (M.rel_triangle _ _ _).trans (add_le_add hB (h.rel_sup_le ha hi B))

end ExponentialLayerData
end AuxiliaryTheory.PlanarValuation.PartitionRankIntegral
