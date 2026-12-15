/- Reading edition
Proves existence of stable split models by induction on component count, removing negative
degree and degree zero nodes via the reduction and insertion steps
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem model_reduction_of_inputs : ModelReductionOfInputs := by
  intro K hN hAux hH hT hLocal L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), S.n = n → IsPreModel b.1 M →
      ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b.1 M' ∧ S'.IsStableDegreeData ∧ ∀ j, PreservesConstantsAndValuation L b.1 j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b.1 M' ∧ S'.n < S.n ∧
        ∀ j, PreservesConstantsAndValuation L b.1 j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j) →
        ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b.1 M' ∧ S'.IsStableDegreeData ∧ ∀ j, PreservesConstantsAndValuation L b.1 j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, hIh⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => hIh j hj (h3 j hj h)⟩
    by_cases hS : S.HasNonnegDegrees
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.nodeSupport2, S.d β.1 = 0 ∧ S.d (S.other4 β).1 = 0
    · exact step (hLocal L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := hAux L Ω F S S' M M' e E new hE R
    have hFixed66 : S'.HasNonnegDegrees := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.genus2]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.newBranchProps β hβ).2.1⟩
    have hDegSwap : ∀ β ∈ S.nodeSupport2, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.other4 (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.other4 β ∈ E
      · have := (R.cut _ h2).2
        rw [S.mapEq] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨hFixed66, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (hFixed66 _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.map_inl3 β' i hi.symm
      exact hDegSwap β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.mapEq]
      · exact iff_not_comm.mp (hDegSwap β (hE β hβ).1)
      · exact iff_not_comm.mp (hDegSwap _ (S.swap_mem_branches_iff.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.hFixed66 γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
