/- Reading edition
States that two entire functions on ℂ^g admit a reduced quotient representation through
which every other representation factors, and that this implies periodic quotient
factorization.
-/

module
public import P.AbelianHeights.P.PeriodicMeromorphicFactorization

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def entireQuotientGcd : Prop :=
  ∀ (g : ℕ) (G H : (Fin g → ℂ) → ℂ), Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    ∃ A B : (Fin g → ℂ) → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ z, G z * B z = H z * A z) ∧
      ∀ A' B' : (Fin g → ℂ) → ℂ, Differentiable ℂ A' → Differentiable ℂ B' →
        (∀ z, G z * B' z = H z * A' z) →
          ∃ C : (Fin g → ℂ) → ℂ, Differentiable ℂ C ∧ ∀ z, B' z = C z * B z

def gcdToPeriodicFactorization : Prop :=
  entireQuotientGcd → periodicQuotientFactorization

end ArithmeticCore.AbelianHeights2
