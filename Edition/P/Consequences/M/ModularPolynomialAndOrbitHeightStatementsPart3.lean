/- Reading edition
Defines Hecke representatives and maximal orbit height, then formulates modular polynomial
identities, integrality of j at fixed points and a bound on summed orbit heights.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def heckeRepresentatives (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.1 * x.2.2 = m ∧ x.2.1 < x.2.2

noncomputable def orbitHeight (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

def PrimeDiagonalModularPolynomial : Prop :=
  ∀ l : ℕ, l.Prime → ∃ F : Polynomial ℤ, F.natDegree = 2 * l ∧ F.leadingCoeff = -1 ∧
    F.map (Int.castRingHom (ZMod l)) = -(Polynomial.X ^ l - Polynomial.X) ^ 2 ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ heckeRepresentatives l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modularJ τ) = ∏ x ∈ heckeRepresentatives l, (modularJ τ - modularJ (pt x))

def NonsquareDiagonalModularPolynomial : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∃ F : Polynomial ℤ, IsUnit F.leadingCoeff ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ heckeRepresentatives m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modularJ τ) = ∏ x ∈ heckeRepresentatives m, (modularJ τ - modularJ (pt x))

def NonsquareFixedPointJIntegrality : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), ¬ IsSquare A.det → ∀ τ : ℍ,
    (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1) → IsIntegral ℤ (modularJ τ)

def HeckeOrbitHeightSumBound : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ τ : ℍ, τ ∈ ModularGroup.fd → τ.im ≤ 2 → ∀ pt : ℕ × ℕ × ℕ → ℍ,
    (∀ x ∈ heckeRepresentatives m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
    ∑ x ∈ heckeRepresentatives m, orbitHeight (pt x) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m)

end ArithmeticResults
