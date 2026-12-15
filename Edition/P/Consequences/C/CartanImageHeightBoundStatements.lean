/- Reading edition
Defines a normaliser-of-Cartan Galois image condition, no complex multiplication, ternary
theta kernels and Weil representation data, and states height and prime-size bounds for
elliptic curves over number fields with such images.
-/

module
public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def IsAnisotropicTraceless {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ ∀ a : ZMod p, a ^ 2 + J.det ≠ 0

def HasCartanNormalizerImage {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e J, IsTorsionBasis W p e ∧ IsAnisotropicTraceless J ∧ ∀ σ, ∃ s : ℤˣ, ∀ a b,
    galoisAction W σ (e a) = e b → galoisAction W σ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)

def NoComplexMultiplication {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), IsCompatiblePeriodPair (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def hugePrimeThreshold : ℕ := 2 ^ 2 ^ 160

def heightOrRadicalBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    hugePrimeThreshold ≤ p → 2 * finrank ℚ F + 1 < p → HasCartanNormalizerImage W p →
      ht (jInv2 W) ≤ log p ^ 21 ∨
        logarithmicRadical2 (jInv2 W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv2 W) + 50 * log p

def heightBoundStatement : Prop :=
  ∀ (d : ℕ) (A : ℝ), FieldInequalityAt d (1 / 50) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → hugePrimeThreshold ≤ p → 2 * d + 1 < p →
      HasCartanNormalizerImage W p → ht (jInv2 W) ≤ log p ^ 21 + 50 * |A| * (1 + log |(discr F : ℝ)|)

def primeBoundHypothesis (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → NoComplexMultiplication W →
    p.Prime → HasCartanNormalizerImage W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv2 W)) ^ γ

def uniformPrimeBound : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), primeBoundHypothesis c γ → FieldInequalityAt d (1 / 50) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → NoComplexMultiplication W → p.Prime → HasCartanNormalizerImage W p →
        (p : ℝ) ≤ hugePrimeThreshold + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def IsTernaryThetaKernel (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) : Prop :=
  (∀ v, κ v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0) ∧
  (∀ v w, κ (v + 24 • w) = κ v) ∧ ∀ t : ℤ, IsCoprime t 6 → ∃ c : ℂ, ∀ x : Fin 3 → ℤ,
    ∑ y : Fin 3 → Fin 24, (κ fun i => (y i : ℕ)) *
      Complex.exp (-2 * π * Complex.I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * κ x

def admissibleParams (p n s k : ℕ) : Prop :=
  (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p ∧
    (p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10)

variable {p : ℕ} [Fact p.Prime]

noncomputable def thetaComponent (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑' v : Fin 3 → ℤ, if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

noncomputable def etaTwist (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  thetaComponent κ τ x * ModularForm.eta τ ^ s

noncomputable def scaledAddChar (t : ZMod p) : ℂ := ZMod.stdAddChar ((48 : ZMod p)⁻¹ * t)

noncomputable def cyclotomicIntegers (p : ℕ) [Fact p.Prime] : Subring ℂ :=
  Subring.closure {(ZMod.stdAddChar (1 : ZMod p) : ℂ)}

def IsWeilRepresentation (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) : Prop :=
  (∀ g, ρ g * (ρ g)ᴴ = 1) ∧ (∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ cyclotomicIntegers p) ∧
  (∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∃ c : ℂ, ∀ x y,
    ρ g x y = c * scaledAddChar ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)) ∧
  ∀ g : SL(2, ZMod p), g 1 0 = 0 → ∃ c : ℂ, (g 0 0 = 1 → c = 1) ∧ ∀ x y,
    ρ g x y = if y = g 0 0 * x then c * scaledAddChar (g 0 0 * g 0 1 * x ^ 2) else 0

noncomputable def tensorAction (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : ℂ := ∑ y : Fin 3 → ZMod p, (∏ i, ρ g (x i) (y i)) * φ y

noncomputable def cartanNormalizer (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset SL(2, ZMod p) :=
  Finset.univ.filter fun g => g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)

noncomputable def averageOverNormalizer (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ cartanNormalizer J, tensorAction ρ g φ

def IsScaledEisensteinPair (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) : Prop :=
  μ ≠ 0 ∧ c₄ = μ ^ 4 * ModularForm.E₄ τ ∧ c₆ = μ ^ 6 * ModularForm.E₆ τ

end ArithmeticResults
