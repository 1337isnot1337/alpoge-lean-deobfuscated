/- Reading edition
Defines a height bound for roots of nonzero specialized polynomials and the implication
deriving it from a quotient height estimate.
-/

import P.Vojta.G.GrowthFunctionThresholdStepping

section

noncomputable section
namespace ArithmeticCore.V.Vojta.Implicit
open StatementData NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def ImplicitDerivativeHeightBound : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), UnivariateCoefficientBound g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def ImplicitDerivativeHeightFromQuotient : Prop := ∀ G G', Lift G G' → QuotientHeightBound G → ImplicitDerivativeHeightBound G'

end ArithmeticCore.V.Vojta.Implicit
