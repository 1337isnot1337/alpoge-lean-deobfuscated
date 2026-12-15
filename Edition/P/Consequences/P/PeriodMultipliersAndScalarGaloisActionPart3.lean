/- Reading edition
Formulates algebraicity and conjugation properties of period lattice multipliers, a prime
bound for scalar Galois action on torsion, and a conditional large-prime reduction.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open NumberField Module IsDedekindDomain

def HasLatticeMultiplier {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, IsCompatiblePeriodPair (W₁.map σ) L₁ ∧ IsCompatiblePeriodPair (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def PeriodMultiplierAlgebraicity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → HasLatticeMultiplier W₁ W₂ σ α → IsAlgebraic ℚ α

def PeriodMultiplierConjugation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → HasLatticeMultiplier W₁ W₂ σ α →
      HasLatticeMultiplier W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def HasScalarTorsionGaloisAction {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsTorsionBasis W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, galoisAction W σ (e v) = e (c • v)

def ScalarTorsionPrimeBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (jInv2 W) ≤ 1 → HasScalarTorsionGaloisAction W p →
      p ≤ 144 * finrank ℚ F + 1

def LargePrimeGaloisImageReduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → HasCompatibleTorsionBases W₁ W₂ p → ¬ HasNoNonzeroLatticeMap W₁ W₂ →
      (NoComplexMultiplication W₁ → GaloisImageContainsSL W₁ p) → HasBaseFieldLatticeMap W₁ W₂

def PeriodAndScalarBoundReduction : Prop :=
  CompatiblePeriodPairExists → WeierstrassPFiberDescription → ScalarTorsionPrimeBound → LargePrimeGaloisImageReduction

end ArithmeticResults
