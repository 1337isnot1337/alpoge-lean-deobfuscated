/- Reading edition
Defines exponential layer data for monotone families of submodules and proves the relative
rank of a spanned union equals the integral of a·e^(aβ)·f(β) over β.
-/

module

public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PathDensity

section real
variable {f : ℝ → ℝ} {a : ℝ}

theorem integral_mul_exp_linear (a p q : ℝ) :
    ∫ β in p..q, a * Real.exp (a * β) = Real.exp (a * q) - Real.exp (a * p) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun β => Real.exp (a * β))
    (fun x _ => ?_)
    ((by fun_prop : Continuous fun β => a * Real.exp (a * β)).intervalIntegrable _ _)
  have := ((hasDerivAt_id x).const_mul a).exp
  simp only [id, mul_one] at this
  simpa only [mul_comm (Real.exp _)] using this

theorem intervalIntegrable_exp_mul_antitone (hf : Antitone f) (a p q : ℝ) :
    IntervalIntegrable (fun β => a * Real.exp (a * β) * f β) volume p q :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)

theorem right_endpoint_le_exp_integral (hf : Antitone f) (ha : 0 < a) {p q : ℝ} (h : p ≤ q) :
    (Real.exp (a * q) - Real.exp (a * p)) * f q ≤
      ∫ β in p..q, a * Real.exp (a * β) * f β := by
  rw [← integral_mul_exp_linear, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
    (intervalIntegrable_exp_mul_antitone hf a p q)
    fun β hβ => mul_le_mul_of_nonneg_left (hf hβ.2) (mul_nonneg ha.le (Real.exp_pos _).le)

theorem exp_integral_le_left_endpoint (hf : Antitone f) (ha : 0 < a) {p q : ℝ} (h : p ≤ q) :
    ∫ β in p..q, a * Real.exp (a * β) * f β ≤
      (Real.exp (a * q) - Real.exp (a * p)) * f p := by
  rw [← integral_mul_exp_linear, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on h (intervalIntegrable_exp_mul_antitone hf a p q)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun β hβ => mul_le_mul_of_nonneg_left (hf hβ.1) (mul_nonneg ha.le (Real.exp_pos _).le)

theorem exp_mul_le_integral_Iic (hf : Antitone f) (ha : 0 < a)
    (hi : Integrable fun β => a * Real.exp (a * β) * f β) (q : ℝ) :
    Real.exp (a * q) * f q ≤ ∫ β in Iic q, a * Real.exp (a * β) * f β := by
  have e : ∫ β in Iic q, a * Real.exp (a * β) * f q = Real.exp (a * q) * f q := by
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Iic ha]
    field_simp
  rw [← e]
  refine setIntegral_mono_on (((integrableOn_exp_mul_Iic ha q).const_mul a).mul_const _)
    hi.integrableOn measurableSet_Iic fun β hβ => ?_
  exact mul_le_mul_of_nonneg_left (hf hβ) (mul_nonneg ha.le (Real.exp_pos _).le)
end real

variable {M : StrictMeasuredSystem.{0} ℚ} {σ : Type} [Fintype σ]

structure ExponentialLayerData (K : M.toSubmoduleModel.Sub σ) (S : ℝ → ℝ → M.toSubmoduleModel.Sub σ) (P : ℝ → M.toSubmoduleModel.Sub σ)
    (f : ℝ → ℝ) : Prop where
  bot_le : ∀ β c, K ≤ S β c
  mono : ∀ {β β' c c'}, β' ≤ β → c ≤ c' → S β c ≤ S β' c'
  mono23 : Monotone P
  le : ∀ β c, S β c ≤ P c
  anti : Antitone f
  nonneg : ∀ β, 0 ≤ f β
  rel : ∀ β c, M.rel (S β c) K = ENNReal.ofReal (Real.exp c * f β)
  pure : ∀ β {c c'}, c' ≤ c →
    M.rel (S β c) (P c') = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β)

namespace ExponentialLayerData
variable {K : M.toSubmoduleModel.Sub σ} {S : ℝ → ℝ → M.toSubmoduleModel.Sub σ} {P : ℝ → M.toSubmoduleModel.Sub σ} {f : ℝ → ℝ}
  (h : ExponentialLayerData K S P f) {a : ℝ}
include h

private theorem weighted_exp_nonneg (ha : 0 < a) (β : ℝ) : 0 ≤ a * Real.exp (a * β) * f β :=
  mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (h.nonneg β)

theorem rel_same_layer (β : ℝ) {c c' : ℝ} (hc : c' ≤ c) :
    M.rel (S β c) (S β c') = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β) := by
  have e := M.rel_add (h.bot_le β c') (h.mono le_rfl hc)
  rw [h.rel, h.rel, show Real.exp c * f β = (Real.exp c - Real.exp c') * f β + Real.exp c' * f β
    by ring, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (h.nonneg β))
    (mul_nonneg (Real.exp_pos _).le (h.nonneg β))] at e
  exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e).symm

theorem rel_sup_layer_eq {T : M.toSubmoduleModel.Sub σ} {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c' ≤ c)
    (h₁ : S β' c' ≤ T) (h₂ : T ≤ P c') :
    M.rel (T ⊔ S β c) K = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β) + M.rel T K := by
  have hT : M.rel (S β c) T = ENNReal.ofReal ((Real.exp c - Real.exp c') * f β) :=
    le_antisymm ((M.rel_anti_right _ ((h.mono hβ le_rfl).trans h₁)).trans_eq (h.rel_same_layer β hc))
      ((h.pure β hc).symm.trans_le (M.rel_anti_right _ h₂))
  rw [M.rel_add ((h.bot_le β' c').trans h₁) le_sup_left, M.rel_sup_left_comm, hT]

theorem exists_submodule_ge_scaled_integral (ha : 0 < a) {V : M.toSubmoduleModel.Sub σ} (hV : ∀ β, S β (a * β) ≤ V) (p : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) :
    ∃ T, S (p + n * δ - δ) (a * (p + n * δ - δ)) ≤ T ∧ T ≤ P (a * (p + n * δ - δ)) ∧ T ≤ V ∧
      ENNReal.ofReal (Real.exp (-(a * δ)) * ∫ β in p..p + n * δ, a * Real.exp (a * β) * f β) ≤
        M.rel T K := by
  induction n with
  | zero => exact ⟨_, le_rfl, h.le _ _, hV _, by simp⟩
  | succ n ih =>
    obtain ⟨T, h₁, h₂, h₃, h₄⟩ := ih
    have hxy : p + n * δ - δ ≤ p + n * δ := by linarith
    have hMulLe22 := mul_le_mul_of_nonneg_left hxy ha.le
    rw [show p + ((n + 1 : ℕ) : ℝ) * δ - δ = p + n * δ by push_cast; ring,
      show p + ((n + 1 : ℕ) : ℝ) * δ = p + n * δ + δ by push_cast; ring]
    refine ⟨T ⊔ S (p + n * δ) (a * (p + n * δ)), le_sup_right,
      sup_le (h₂.trans (h.mono23 hMulLe22)) (h.le _ _), sup_le h₃ (hV _), ?_⟩
    rw [h.rel_sup_layer_eq hxy hMulLe22 h₁ h₂, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_mul_antitone h.anti a _ _) (intervalIntegrable_exp_mul_antitone h.anti a _ _)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl h₄))
    have key := mul_le_mul_of_nonneg_left (exp_integral_le_left_endpoint h.anti ha
      (show p + n * δ ≤ p + n * δ + δ by linarith)) (Real.exp_pos (-(a * δ))).le
    rw [← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add,
      show -(a * δ) + a * (p + n * δ + δ) = a * (p + n * δ) by ring,
      show -(a * δ) + a * (p + n * δ) = a * (p + n * δ - δ) by ring] at key
    linarith

theorem interval_integral_le_of_rel_eq {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ}
    (hWitness : 0 ≤ v) (hrel : M.rel V K = ENNReal.ofReal v) {p q : ℝ} (hpq : p ≤ q) :
    ∫ β in p..q, a * Real.exp (a * β) * f β ≤ v := by
  have ht := (((tendsto_const_div_atTop_nhds_zero_nat (q - p)).const_mul a).neg.rexp).mul_const
    (∫ β in p..q, a * Real.exp (a * β) * f β)
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at ht
  refine le_of_tendsto ht (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  obtain ⟨T, -, -, hT, hle⟩ := h.exists_submodule_ge_scaled_integral ha hV p (div_nonneg (sub_nonneg.2 hpq) n.cast_nonneg) n
  rw [show p + n * ((q - p) / n) = q by
    field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]; ring] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hWitness).1
    (hle.trans ((M.rel_mono_left hT K).trans hrel.le))

theorem integrable_and_integral_le_rel {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ}
    (hWitness : 0 ≤ v) (hrel : M.rel V K = ENNReal.ofReal v) :
    (Integrable fun β => a * Real.exp (a * β) * f β) ∧
      ∫ β, a * Real.exp (a * β) * f β ≤ v := by
  have hb (n : ℕ) : ∫ β in -(n : ℝ)..n, a * Real.exp (a * β) * f β ≤ v :=
    h.interval_integral_le_of_rel_eq ha hV hWitness hrel (neg_le_self n.cast_nonneg)
  have hn : ∀ β, ‖a * Real.exp (a * β) * f β‖ = a * Real.exp (a * β) * f β :=
    fun β => Real.norm_of_nonneg (h.weighted_exp_nonneg ha β)
  have hlo : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hi : Integrable fun β => a * Real.exp (a * β) * f β :=
    integrable_of_intervalIntegral_norm_bounded v
      (fun n => (intervalIntegrable_exp_mul_antitone h.anti a _ _).1)
      hlo tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => by simpa only [hn] using hb n)
  exact ⟨hi, le_of_tendsto'
    (intervalIntegral_tendsto_integral hi hlo tendsto_natCast_atTop_atTop) hb⟩

theorem rel_sup_le_integral_Iic (ha : 0 < a) (hi : Integrable fun β => a * Real.exp (a * β) * f β)
    (B : Finset ℝ) : ∀ b, (∀ β ∈ B, β ≤ b) → M.rel ((B.sup fun β => S β (a * β)) ⊔ S b (a * b)) K ≤
      ENNReal.ofReal (∫ β in Iic b, a * Real.exp (a * β) * f β) := by
  refine Finset.induction_on_max B (fun b _ => ?_) fun m s hs ih b hb => ?_
  · simpa only [Finset.sup_empty, bot_sup_eq, h.rel] using
      ENNReal.ofReal_le_ofReal (exp_mul_le_integral_Iic h.anti ha hi b)
  have hmb := hb m (Finset.mem_insert_self m s)
  have hSupJoinLeP : (s.sup fun β => S β (a * β)) ⊔ S m (a * m) ≤ P (a * m) := sup_le (Finset.sup_le
    fun x hx => (h.le _ _).trans (h.mono23 (mul_le_mul_of_nonneg_left (hs x hx).le ha.le)))
    (h.le _ _)
  simp only [Finset.sup_insert]
  rw [sup_comm (S m (a * m)), h.rel_sup_layer_eq hmb (mul_le_mul_of_nonneg_left hmb ha.le) le_sup_right hSupJoinLeP]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (right_endpoint_le_exp_integral h.anti ha hmb))
    (ih m fun x hx => (hs x hx).le)).trans_eq ?_
  rw [← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hmb fun β _ => h.weighted_exp_nonneg ha β)
    (setIntegral_nonneg measurableSet_Iic fun β _ => h.weighted_exp_nonneg ha β),
    ← intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic m)) hi.integrableOn,
    sub_add_cancel]

theorem rel_sup_le (ha : 0 < a) (hi : Integrable fun β => a * Real.exp (a * β) * f β)
    (B : Finset ℝ) : M.rel ((B.sup fun β => S β (a * β)) ⊔ K) K ≤
      ENNReal.ofReal (∫ β, a * Real.exp (a * β) * f β) := by
  obtain ⟨b, hb⟩ := B.bddAbove
  refine (M.rel_mono_left (sup_le_sup_left (h.bot_le b (a * b)) _) K).trans
    ((h.rel_sup_le_integral_Iic ha hi B b fun β hβ => hb hβ).trans (ENNReal.ofReal_le_ofReal ?_))
  exact setIntegral_le_integral hi (Eventually.of_forall fun β => h.weighted_exp_nonneg ha β)

theorem rel_eq_integral_of_finite_approx {V : M.toSubmoduleModel.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v : ℝ}
    (hWitness : 0 ≤ v) (hrel : M.rel V K = ENNReal.ofReal v)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B : Finset ℝ, M.rel V ((B.sup fun β => S β (a * β)) ⊔ K) ≤ ε) :
    (Integrable fun β => a * Real.exp (a * β) * f β) ∧ v = ∫ β, a * Real.exp (a * β) * f β := by
  obtain ⟨hi, hle⟩ := h.integrable_and_integral_le_rel ha hV hWitness hrel
  refine ⟨hi, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hle⟩
  obtain ⟨B, hB⟩ := span (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have h0 : 0 ≤ ∫ β, a * Real.exp (a * β) * f β := integral_nonneg fun β => h.weighted_exp_nonneg ha β
  rw [← ENNReal.ofReal_le_ofReal_iff (by linarith), ENNReal.ofReal_add h0 hε.le, ← hrel, add_comm]
  exact (M.rel_triangle V _ K).trans (add_le_add hB (h.rel_sup_le ha hi B))

end ExponentialLayerData
end AuxiliaryTheory.PlanarValuation.PathDensity
