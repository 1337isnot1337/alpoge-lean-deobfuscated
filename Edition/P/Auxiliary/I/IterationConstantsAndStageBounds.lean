/- Reading edition
Records arithmetic constraints on iteration constants and per-stage bounds and derives
elementary inequalities. Iterates a transfer step to show that repeatedly halving node
bounds preserves permutation expansions across stages.
-/

module

public import P.Auxiliary.T.TransferStepBudgetComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

structure IterationConstants (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace IterationConstants
variable {c q C : ℕ} (h : IterationConstants c q C)
include h

lemma twice_pow_le : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma quadratic_cost_le : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma reset_exponent_le : q ≤ C := by
  have := h.twice_pow_le; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma add_eight_le : c + 8 ≤ C := by
  have := h.reset_exponent_le; have := h.reset; omega
lemma constant_pow_pos (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.add_eight_le; omega)

lemma load_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.add_eight_le; nlinarith

lemma extended_state_factor_count_le (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.quadratic_cost_le

lemma raised_context_size_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ValueContext (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (pow_mono_exponent (z := z) h.reset_exponent_le) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.twice_pow_le
  rw [mul_assoc] at h3; omega

lemma context_capacity_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ValueContext (Fin z) z) : Γ.budget c ≤ C * (Γ.S + z ^ C) :=
  (FiniteConstructions.context_capacity_le (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.raised_context_size_le Γ))

end IterationConstants

structure IterationBounds (𝒜 : ExpansionContext) (C e I nR K level4 s B : ℕ) (x : ℝ) : Prop where
  kBound2 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  hNodesLt : C ^ I * level4 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  activeBoolBitCount : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace IterationBounds
variable {𝒜 : ExpansionContext} {c q C e I nR K level4 s B : ℕ} {x : ℝ} (hc : IterationConstants c q C)
  (sd : IterationBounds 𝒜 C e (I + 1) nR K level4 s B x)
include hc sd

omit sd in
lemma index_budget_step (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.extended_state_factor_count_le B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma scaled_parameter_step_le : C ^ I * (c * level4) ≤ C ^ (I + 1) * level4 := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.add_eight_le; omega))

lemma next_load_le : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.load_bound K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : StepBudget 𝒜 c nR K level4 (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (next_load_le hc sd))
  hNodesLt := ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (scaled_parameter_step_le hc)).trans_lt
    (sd.hNodesLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((index_budget_step hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.extended_state_factor_count_le B) (hc.context_capacity_le _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.add_eight_le; gcongr <;> omega
      _ ≤ _ := sd.size
  activeBoolBitCount := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.add_eight_le.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.activeBoolBitCount

lemma exists_power_series_correction : IterationBounds ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * level4) s B (x / 2) where
  kBound2 := by have := sd.kBound2; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (next_load_le hc sd).trans le_rfl
  hNodesLt := (scaled_parameter_step_le hc).trans_lt sd.hNodesLt
  nodes := by have := (Nat.cast_nonneg _).trans sd.activeBoolBitCount; linarith [sd.nodes]
  index := (index_budget_step hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.raised_context_size_le _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  activeBoolBitCount := by
    have := sd.activeBoolBitCount; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end IterationBounds

private lemma quadratic_bound_halving {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma transferStep.next_permutation_expansion {c q C e f I : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : IterationConstants c q C) {𝒜 : ExpansionContext} {nR N K level4 s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.withinBounds) (hy : 𝒜.satisfiesStageHypotheses hyp) (sd : IterationBounds 𝒜 C e (I + 1) nR K level4 s B x)
    (H : HasPermutationExpansion 𝒜 0 D nR N K level4 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    HasPermutationExpansion ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * level4) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.state_weight_nonneg
  have mv := IterationBounds.move hc sd s'
  refine ((h 𝒜 nR N K level4 (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_bound_halving hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.kBound2
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma transferStep.iterate2 {c q C e f : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : IterationConstants c q C) (I : ℕ) :
    ∀ (𝒜 : ExpansionContext) (nR N K level4 s B k' : ℕ) (x : ℝ), 𝒜.withinBounds → 𝒜.satisfiesStageHypotheses hyp →
    k' = 𝒜.k + e * I → IterationBounds 𝒜 C e I nR K level4 s B x →
    HasPermutationExpansion 𝒜 0 D nR N K level4 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : ValueContext (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasPermutationExpansion { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * level4) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K level4 s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K level4 s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.exists_power_series_correction hc)
      (transferStep.next_permutation_expansion h hl hw hc ok hy sd H)
    have hN := IterationBounds.index_budget_step (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.raised_context_size_le _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (IterationBounds.index_budget_step hc _) hN le_rfl (IterationBounds.scaled_parameter_step_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma transferStep.exists_iterated_contraction {c e f : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, IteratedContraction hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, IterationConstants c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K level4 s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := transferStep.iterate2 h hl hw hc I 𝒜 nR N K level4 s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_eight_le

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
