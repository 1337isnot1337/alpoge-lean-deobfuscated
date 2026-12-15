/- Reading edition
Defines period lattice vectors and theta automorphy factors, then states that
quasi-periodic entire quotients normalize to theta-type factors and become homogeneous
polynomials in level-M theta functions, combining these steps.
-/

module
public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial Complex

variable {g : ℕ}

def periodLatticeVector (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g ⊕ Fin g → ℤ) : Fin g → ℂ :=
  (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def thetaAutomorphyFactor (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (m : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (e * (-(Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ
      Ω *ᵥ fun j => (M : ℂ) * m (Sum.inl j))) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ z)))

def quasiPeriodicQuotientRepresentation : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + periodLatticeVector M Ω m) * H z = G z * H (z + periodLatticeVector M Ω m)) →
    ∃ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (A B : (Fin g → ℂ) → ℂ), Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ m z, A (z + periodLatticeVector M Ω m) = exp (α m + β m ⬝ᵥ z) * A z) ∧
      (∀ m z, B (z + periodLatticeVector M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def normalizeAutomorphyFactor2 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (B : (Fin g → ℂ) → ℂ), Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + periodLatticeVector M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) →
    ∃ (e : ℕ) (S : (Fin g → ℂ) → ℂ), Differentiable ℂ S ∧ (∃ z, S z ≠ 0) ∧
      ∀ m z, S (z + periodLatticeVector M Ω m) * exp (α m + β m ⬝ᵥ z) = thetaAutomorphyFactor M Ω e m z * S z

def quasiPeriodicIsThetaPolynomial : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + periodLatticeVector M Ω m) = thetaAutomorphyFactor M Ω e m z * F z) →
    ∃ P : MvPolynomial (ThetaCharacteristic g M) ℂ, P.IsHomogeneous e ∧
      ∀ z, F z = eval (fun c => thetaSeries M Ω z c) P

def thetaPolynomialRepresentationAssembly : Prop :=
  quasiPeriodicQuotientRepresentation → normalizeAutomorphyFactor2 → quasiPeriodicIsThetaPolynomial → periodicQuotientIsThetaRatio

end ArithmeticCore.AbelianHeights2
