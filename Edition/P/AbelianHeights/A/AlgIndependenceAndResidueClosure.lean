/- Reading edition
Defines two propositions, one asserting algebraic independence passes to a larger base
field via an algebraic basis, the other asserting residues lie in the closure of residues
of generators.
-/

module
public import P.AbelianHeights.R.ResidueTranscendenceAndGaussValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.GaussUnitTransfer
open Dual
open scoped NNReal

def AlgIndepOverLargerBase : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def ResidueClosureGeneration : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra AlgebraicNumbers3 Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → IsDenominatorBounded (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → IsShiftInvariant.residueOrZero3 w (l x) ∈ Subfield.closure (IsShiftInvariant.residueOrZero3 w '' (l '' S))

end ArithmeticCore.AbelianHeights2.Semistable2.GaussUnitTransfer
