/- Reading edition
States that appending transcendence families through a compositum pair keeps them
algebraically independent, and that a Gauss-unit appended family restricts to Gauss
independence along one embedding.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IntermediateField
open scoped NNReal

namespace BoundedDifferentials

def AppendIndependentCompositum : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
  [Algebra AlgebraicNumbers3 Ω] (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  isCompositumPair a b → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T' → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (Fin.append (a ∘ T) (b ∘ T'))

def SharpFrameGaussRestriction : Prop := forallCompatibleValuations fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), IsSharpFrame s (segmentPoint w b) T' → IsGaussValuation s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    isGaussUnitVia b w (a ∘ T)

end BoundedDifferentials
end ArithmeticCore.AbelianHeights2.Semistable2
