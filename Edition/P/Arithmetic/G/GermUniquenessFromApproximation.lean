/- Reading edition
Uses weak approximation across places and a residue criterion for elements close to
constants to construct functions with prescribed reductions, proving germ uniqueness for
generic roots
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem approx (hC : FunctionFieldInputs) {L : Type} [Field L] (S : NodalConfiguration L) (Z : Finset S.ComponentPlace) (h : ∀ β : S.ComponentPlace, S.K β.1)
    (n : S.ComponentPlace → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.OrderAtLeast3 (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.diffFull L (S.K i)
    (Z.preimage (fun P => (⟨i, P⟩ : S.ComponentPlace)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem integral_and_val_of_close_const (hC : FunctionFieldInputs) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (P : Place5 k K)
    {a : K} {c : k} (h : P.OrderAtLeast3 1 (a - algebraMap k K c)) : P.OrderAtLeast3 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.dualSpan _ _ P 0 _ _ (P.bounded_mono232 zero_le_one h) (P.ordGe_zero_algebraMap hC.valZero c),
    P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h⟩

theorem germ_uniqueness_of_generic_roots : ComponentGermUniquenessReduction := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.saturated_of_lift_base
  let c : S.ComponentPlace → L := fun δ => if δ = γ ∨ δ = S.other4 γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.nodeSupport2 ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => integral_and_val_of_close_const hC _ (hy δ h)
  have reduceScaledValue : ∀ δ, M.reduceScaledValue (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [GaussianRayAgreement.reduceScaledValue, inv_one, one_smul, hM.toIsReductionModel.red_one]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [reduceScaledValue, reduceScaledValue, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.swap_mem_branches_iff.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.swap_injective2.eq_iff, S.swap_involutive.eq_iff, or_comm, @eq_comm _ δ (S.other4 γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.nodeSupport2
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.mapEq])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
