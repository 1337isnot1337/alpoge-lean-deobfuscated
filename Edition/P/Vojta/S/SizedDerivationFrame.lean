/- Reading edition
Defines BoundedFieldSetup, a proposition packaging a derivation frame X with
parameters y, c, and w and a bound g: y is algebraically independent over ℚ,
c generates X.κ, c together with w generates ⊤, the numbers of parameters plus
X.s are at most g, and every c j, w l, and X.T i has algebraic size at most g
relative to y.
-/

import P.Vojta.I.ImportedModelAndStateSizeBounds
import P.Vojta.P.PolynomialRelationTransfer
import P.Vojta.F.FiniteSupportLogProductFormula

section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.FrameSpecialization
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

structure BoundedFieldSetup (g : ℕ) (X : DerivationFrame) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize2 g y (c j)) ∧ (∀ l, AlgOfSize2 g y (w l)) ∧ ∀ i, AlgOfSize2 g y (X.T i)

variable (G : ℕ → ℕ)

end ArithmeticCore.V.Vojta.Field
