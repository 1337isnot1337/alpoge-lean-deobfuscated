/- Reading edition
Uses vanishing moments and chart base change to show that frame data built from period
bounds is stable under Galois automorphisms and has coefficients in the base field.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.U.UpperBaseChangeInputProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem independent_sections_of_frame_transfer : IndependentSectionsOfFrameTransfer := by
  intro sp hSetup _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : Qbar ≃ₐ[F] Qbar) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : Qbar ≃ₐ[F] Qbar) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend Qbar K).2 (γ : Qbar →+* Qbar) (C.ρ γ) (C.hFixed66 γ)
    obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le _ _ Qbar K Qbar _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.selection4 _ _ Qbar K Qbar _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.ramificationIndex y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.forms2 _ _ Qbar K Qbar _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (IsSectionBasis.mem_of_inputs h1 a)).exists
      refine ((hSetup Qbar K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (det_ne_zero_of_eq_identity h3)).2.2 _ h4 _
        (IsSectionBasis.mem_of_inputs h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.bounds10 _ _ Qbar K Qbar _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
