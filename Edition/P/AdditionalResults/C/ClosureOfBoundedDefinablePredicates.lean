/- Reading edition
Proves that predicates defined by bounded integer polynomial systems are closed under
vanishing, nonvanishing, conjunction, finite conjunction, projection and reindexing,
packaging these into the closure-property structure.
-/

import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic
set_option autoImplicit false

namespace SupplementaryConsequences.C.Construction16
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : PolynomialFamilyOverFields γ τ} {P Q : FieldPredicate2 γ}

theorem definable_eq_zero (h : Place2 g p) : Definable3 g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => bounded_rename42 (bounded_coeff_sumAlgEquiv2 b _) _, fun Ω _ c => ?_⟩
  simp only [HasCommonZeroAt, aeval_rename_inl3, e, aeval_sum_eq_zero_iff_coeffs_eq_zero, exists_const]
theorem definable_exists_nonvanishing [Fintype τ] (h : Place2 g p) : Definable3 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => bounded_mono184 (by omega) (bounded_sub7 (bounded_mul50 (bounded_rename42 b _) (bounded_X8 _)) (bounded_mono184 (Nat.zero_le _) bounded_one6)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, eval_specialize4, aeval_rename_of_comp (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [HasCommonZeroAt, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem definable_and2 (h : Definable3 g P) (h' : Definable3 g' Q) : Definable3 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => bounded_mono184 (Nat.le_add_right _ _) (bounded_rename42 (s i) _), fun i => bounded_mono184 (Nat.le_add_left _ _) (bounded_rename42 (s' i) _)⟩
  · simp only [e, e', HasCommonZeroAt, Sum.forall, Sum.elim_inl, Sum.elim_inr, map_presented_submodule, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem definable_forall_fintype [Fintype α] {P : α → FieldPredicate2 γ} (h : ∀ i, Definable3 g (P i)) : Definable3 (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => bounded_mono184 (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (bounded_rename42 (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, HasCommonZeroAt, Sigma.forall, map_presented_submodule, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem definable_exists2 [Fintype α] {P : FieldPredicate2 (γ ⊕ α)} (h : Definable3 g P) : Definable3 (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => bounded_mono184 (Nat.le_add_right _ _) (bounded_rename42 (s i) _), fun Ω _ c => ?_⟩
  simp only [e, HasCommonZeroAt, aeval_rename_sumAssoc]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem definable_comp2 (j : γ → γ') (h : Definable3 g P) : Definable3 g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => bounded_rename42 (s i) _, fun Ω _ c => ?_⟩
  simp only [e, HasCommonZeroAt, map_presented_submodule, Function.comp_id]

theorem coefficientDescent_holds : DefinabilityClosure2 where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => bounded_mono184 h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := definable_eq_zero
  ne := definable_exists_nonvanishing
  and := definable_and2
  all := definable_forall_fintype
  ex := definable_exists2
  reindex2 := definable_comp2

end SupplementaryConsequences.C.Construction16
