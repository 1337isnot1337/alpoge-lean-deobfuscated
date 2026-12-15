/- Reading edition
States that a subfield representing a uniformizer can be enlarged to contain any finite
set, and that a top form over a subfield can be rewritten in any independent coordinate
system there.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling
open Dual

def ExtendRepresentingSubfield : Prop := ∀ (s : FinitePlace5) (L : Subfield AlgebraicNumbers3) (π : AlgebraicNumbers3) (C : Finset AlgebraicNumbers3), RepresentsWithOpposite s s.v L π →
  ∃ (L' : Subfield AlgebraicNumbers3) (π' : AlgebraicNumbers3), L ≤ L' ∧ (C : Set AlgebraicNumbers3) ⊆ L' ∧ RepresentsWithOpposite s s.v L' π'

def TopFormChangeOfCoords : Prop := TopFormCoordinates → TopFormBaseChange → ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → IsFiniteTranscendenceBasis2 AlgebraicNumbers3 f →
    ∃ ψ ∈ K, tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ f

end ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling
