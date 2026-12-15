/- Reading edition
Combines transitivity, extension to relative algebraic closures, and simple extension
steps to extend logarithmic derivative bounds to the ambient field.
-/

module
public import P.Vojta.V.ValuationExtensionAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.TensorValuationExtension

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem DerivationExtensionProperty.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : DerivationExtensionProperty O K₀ K₁) (h₁₂ : DerivationExtensionProperty O K₁ K₂)
    (hle : K₀ ≤ K₁) : DerivationExtensionProperty O K₀ K₂ := by
  intro Ξ hFiltrationRelation
  obtain ⟨auxSet, hAuxSet, h₁⟩ := h₁₂ Ξ hFiltrationRelation
  obtain ⟨candidates, hCandMem2, h₀⟩ := h₀₁ auxSet hAuxSet
  refine ⟨candidates, hCandMem2, fun strict D hD => ?_⟩
  obtain ⟨D₁, hFirstComparison, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, hSecondComparison, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (hSecondComparison x (hle hx)).trans (hFirstComparison x hx), hb₂⟩

def relativeAlgebraicClosure2 (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem mem_relative_algebraic_closure_iff {K : IntermediateField ℚ M} {x : M} : x ∈ relativeAlgebraicClosure2 K ↔ IsAlgebraic K x := by
  rw [relativeAlgebraicClosure2, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_relative_algebraic_closure (K : IntermediateField ℚ M) : K ≤ relativeAlgebraicClosure2 K := fun x hx =>
  mem_relative_algebraic_closure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem is_alg_closed_relative_closure [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (relativeAlgebraicClosure2 K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem extends_to_relative_closure [IsAlgClosed M] (alg : AlgebraicLogDerivativeControl) (hRatMem2 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : DerivationExtensionProperty O K (relativeAlgebraicClosure2 K) := by
  classical
  intro Ξ hFiltrationRelation
  choose! candidates hCandMem2 h using fun x (hx : x ∈ Ξ) => alg M O hRatMem2 K x (mem_relative_algebraic_closure_iff.1 (hFiltrationRelation x hx))
  refine ⟨Ξ.biUnion candidates, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact hCandMem2 x hx g hg

theorem ambient_extension_of_local_steps : AmbientExtensionFromLocalSteps := by
  intro alg simple M _ _ _ O hRatMem2 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ DerivationExtensionProperty O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨relativeAlgebraicClosure2 K₀, le_relative_algebraic_closure K₀, is_alg_closed_relative_closure K₀, by simp,
        extends_to_relative_closure alg hRatMem2 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, hLCover⟩ := ih
      have hLLeSup : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨relativeAlgebraicClosure2 (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (hLLeSup.trans (le_relative_algebraic_closure _)), is_alg_closed_relative_closure _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_relative_algebraic_closure _ hx
        · exact le_relative_algebraic_closure _ (hLLeSup (hs y hy))
      · exact (hLCover.trans (simple M O L hL x) hKL).trans (extends_to_relative_closure alg hRatMem2 _) (hKL.trans hLLeSup)
  intro Ξ _
  obtain ⟨L, -, -, hs, hLCover⟩ := key Ξ
  exact hLCover Ξ hs

end ArithmeticCore.V.TensorValuationExtension
