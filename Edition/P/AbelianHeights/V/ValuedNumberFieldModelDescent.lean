/- Reading edition
States that valued fields admit compatible number-field models containing prescribed
finite sets whose valuations come from the base place.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ExistsBelowPlace
open NumberField
open scoped NNReal

def ValuedModelDescentProp : Prop := CompositumDescent → BaseChangeCompositum → forallNumberFieldModels fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : FinitePlace5) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), IsLocallyDiscreteExtension s v → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* AlgebraicNumbers3) (ψ' : K' →+* F),
      IsCompositum2 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ IsScalarExtensionCompositum a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end ExistsBelowPlace
end ArithmeticCore.AbelianHeights2.Dual
