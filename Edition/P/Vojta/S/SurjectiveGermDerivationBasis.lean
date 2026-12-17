/- Reading edition
Uses the grid boundary property and surjectivity of the index map to establish the
required basis condition for reindexed germ derivations.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
theorem derivation_basis_of_surjective : SurjectiveLiftExpansion := by
  intro hCriterion F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have hGridBoundary : 𝒢'.GridBoundary X L 𝒢'.D := ((hCriterion F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have hElimEq : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hElimEq]
    exact hGridBoundary.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact hGridBoundary.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
