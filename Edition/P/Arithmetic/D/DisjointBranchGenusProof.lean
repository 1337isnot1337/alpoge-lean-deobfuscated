/- Reading edition
Derives a lower bound for the genus plus node count by the component genera plus branch
order defects over disjoint branches, from chart localization and the glued genus
inequality.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem disjoint_branch_genus_bound : DisjointBranchGenusStep := by
  intro hC hG L Ω F _ _ _ _ _ _ b S V hb hV f R hf ⟨hreg, hap⟩
  have K := hC L Ω F b S V hb hV f hf
  let T : S.ComponentPlace → Finset S.ComponentPlace := fun β => (K.fin β).toFinset.erase β
  have mem : ∀ β γ, γ ∈ T β ↔ γ ≠ β ∧ V.Auxiliary3 Ω f β γ := fun β γ => by simp [T]
  let π : S.ComponentPlace → S.ComponentPlace := fun γ => if h : ∃ β ∈ R, γ ∈ T β then h.choose else γ
  have := (hG L Ω F b S V hb hV f (R.biUnion T) π hf fun γ hγ => by
    have h := Finset.mem_biUnion.1 hγ
    have e : π γ = h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [e]
    refine ⟨branch_rel_symm ((mem _ _).1 h2).2, fun h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := Finset.mem_biUnion.1 h3
    exact ((mem _ _).1 h4).1 (hap _ hβ _ h1 ((mem _ _).1 h4).2).symm).1
  rw [Finset.card_biUnion fun β hβ β' hβ' hNe => Finset.disjoint_left.2 fun γ h h' =>
    hNe (hap _ hβ _ hβ' (branch_rel_trans ((mem _ _).1 h).2 (branch_rel_symm ((mem _ _).1 h').2)))] at this
  have e : ∑ β ∈ R, ((V.identifiedPlaceCount Ω f β : ℤ) - 1) = ∑ β ∈ R, ((T β).card : ℤ) := Finset.sum_congr rfl fun β hβ => by
    have := Finset.card_erase_add_one ((K.fin β).mem_toFinset.2 (branch_rel_refl V (hreg β hβ)))
    rw [ReductionData5.identifiedPlaceCount, Set.ncard_eq_toFinset_card _ (K.fin β), ← this]
    push_cast
    ring
  rw [e]
  exact_mod_cast this

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
