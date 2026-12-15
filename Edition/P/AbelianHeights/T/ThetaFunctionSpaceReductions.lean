/- Reading edition
States that lattice-periodic entire functions are constant, that weight-one theta
functions are spanned by the theta basis, and that higher-weight ones decompose into sums
of products.
-/

module
public import P.AbelianHeights.T.ThetaFunctionLinearSystemReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial Complex

variable {g : ℕ}

def periodicEntireConstant : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + periodLatticeVector M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def thetaFunctionsSpannedByBasis : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + periodLatticeVector M Ω m) = thetaAutomorphyFactor M Ω 1 m z * F z) →
    ∃ a : ThetaCharacteristic g M → ℂ, ∀ z, F z = ∑ c, a c * thetaSeries M Ω z c

def thetaProductDecomposition : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + periodLatticeVector M Ω m) = thetaAutomorphyFactor M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + periodLatticeVector M Ω m) = thetaAutomorphyFactor M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + periodLatticeVector M Ω m) = thetaAutomorphyFactor M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def thetaSpaceReduction : Prop :=
  periodicEntireConstant → thetaFunctionsSpannedByBasis → thetaProductDecomposition → quasiPeriodicIsThetaPolynomial

end ArithmeticCore.AbelianHeights2
