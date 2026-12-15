/- Reading edition
States that lattice-quasiperiodic quotients of entire functions factor through entire
functions with exponential automorphy, that such factors normalize to linear exponents,
and their combined implication.
-/

module
public import P.AbelianHeights.T.ThetaFunctionLinearSystemReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

def periodicQuotientFactorization : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + periodLatticeVector M Ω m) * H z = G z * H (z + periodLatticeVector M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + periodLatticeVector M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def normalizeAutomorphyFactor : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + periodLatticeVector M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + periodLatticeVector M Ω m)) * B (z + periodLatticeVector M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def automorphyNormalizationImplication : Prop :=
  periodicQuotientFactorization → normalizeAutomorphyFactor → quasiPeriodicQuotientRepresentation

end ArithmeticCore.AbelianHeights2
