/- Reading edition
Defines tensor product functionals on polynomials in block variables and states
propositions on linearity, separation by tensor functionals, product compatibility, and a
Cramer substitution identity.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial Matrix

namespace SubstitutionHeightReduction

def blockExponent {s g : ℕ} (μ : Fin s × Fin g →₀ ℕ) (b : Fin s) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => μ (b, j)

def tensorFunctional {s g : ℕ} {κ : Type} (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ) (c : Fin s → κ) :
    MvPolynomial (Fin s × Fin g) ℂ →ₗ[ℂ] ℂ :=
  (basisMonomials (Fin s × Fin g) ℂ).constr ℂ fun μ => ∏ b, h (c b) (monomial (blockExponent μ b) 1)

def HarmonicPairingLinear : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
  (c : ThetaCharacteristic g M × ThetaCharacteristic g M), sourceSiegel τ → IsLinearMap ℂ (harmonicPairing τ c)

def TensorSeparation : Prop := ∀ (g s n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
  (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ),
  (∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n → ∃ c, h c P ≠ 0) →
  ∀ Q : MvPolynomial (Fin s × Fin g) ℂ, Q ≠ 0 → Q.totalDegree ≤ n →
    ∃ c : Fin s → κ, tensorFunctional h c Q ≠ 0

def TensorFunctionalProduct : Prop := ∀ (g s D : ℕ) (κ : Type) (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
  (c : Fin s → κ) (k : Fin D → Fin s) (ℓ : Fin D → MvPolynomial (Fin g) ℂ),
  tensorFunctional h c (∏ t, rename (fun j => (k t, j)) (ℓ t)) = ∏ b, h (c b) (∏ t with k t = b, ℓ t)

def CramerSubstitutionIdentity : Prop := ∀ (g s D : ℕ) (ε : Type) [Fintype ε] [DecidableEq ε] (h : ε → Fin g → ℂ)
  (Λ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → ε) (Ψ : MvPolynomial (Fin s × Fin g) ℂ), IsUnit Λ.det →
  Ψ.IsHomogeneous D →
  aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
      (aeval (fun q : Fin s × Fin g => ∑ e, C (h e q.2) * X (q.1, e)) Ψ) =
    C ((Matrix.of fun i => h (E i) ᵥ* Λ).det ^ D) *
      aeval (fun q : Fin s × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) Ψ

end SubstitutionHeightReduction

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
