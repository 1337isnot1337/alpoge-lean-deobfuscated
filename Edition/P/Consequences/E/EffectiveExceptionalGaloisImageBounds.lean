/- Reading edition
Defines explicit constants and conditional bounds for exceptional j-invariants, integral
curve invariants and thresholds guaranteeing that the Galois image contains SL2.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve

def HeightConductorBoundFamily (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, FieldInequalityAt d (1 / (n + 1)) (A d n)

def NaturalAbcBound (K : ℕ → ℕ) : Prop := ∀ n : ℕ, AbcInequalityAt (1 / (n + 1)) (K n)

def baseHeightConstant : ℕ := 80

def exceptionalJHeightConstant (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 43 * A d 3599 + 3800

def linearHeightBound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := 85 * g + exceptionalJHeightConstant A d * (g + 1)

def exponentialCoefficientBound (d H : ℕ) : ℕ := (2 * 27 ^ (d * H)) ^ d

def coefficientCountBound (d c : ℕ) : ℕ := d * (2 * c + 1) ^ (d + 1)

def exceptionalJCoefficientBound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  exponentialCoefficientBound d (linearHeightBound A d g)

def exceptionalJCountBound (A : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := coefficientCountBound d (exceptionalJCoefficientBound A d g)

def invariantPowerThreshold (k : ℕ) : ℕ := 2 ^ 1800 * k ^ 13

def naturalAbcRadicalThreshold (K : ℕ → ℕ) : ℕ := invariantPowerThreshold (K 82) + 1

def rationalInvariantBound (A : ℕ → ℕ → ℕ) : ℕ := 3 ^ exceptionalJHeightConstant A 1

def ExceptionalJDenominatorRadicalBound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ GaloisImageContainsSL W p → logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + C

def ExceptionalJConductorHeightBound (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    13 ≤ p → ¬ GaloisImageContainsSL W p →
      ht (jInv2 W) ≤ 85 * logConductorTwoSupport W + B (finrank ℚ F) * (1 + log |(discr F : ℝ)|)

def exceptionalJSet (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Set F :=
  {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = jInv2 W ∧
    (∀ v ∉ S, condExp2 v W ≤ 1) ∧ p.Prime ∧ 13 ≤ p ∧ ¬ GaloisImageContainsSL W p}

def DiscriminantAndNormBound (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) : Prop :=
  (discr F).natAbs ≤ 2 ^ g ∧ ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g

def HasBoundedAnnihilatingPolynomial2 {F : Type} [Field F] (d c : ℕ) (x : F) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, (P.coeff i).natAbs ≤ c) ∧
    Polynomial.aeval x P = 0

def UniformJHeightBound2 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscriminantAndNormBound F S g → ∀ j ∈ exceptionalJSet F S, ht j ≤ H (finrank ℚ F) g

def ExceptionalJPolynomialBound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscriminantAndNormBound F S g → ∀ j ∈ exceptionalJSet F S,
      HasBoundedAnnihilatingPolynomial2 (finrank ℚ F) (c (finrank ℚ F) g) j

def ExceptionalJCardinalityBound (m : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
    DiscriminantAndNormBound F S g → (exceptionalJSet F S).encard ≤ m (finrank ℚ F) g

def LargeRadicalGaloisImageBound (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ curveWeightedRadical W →
    p.Prime → 13 ≤ p → GaloisImageContainsSL (W.baseChange ℚ) p

def ExceptionalIntegralInvariantBound (M : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → p.Prime → 13 ≤ p →
    ¬ GaloisImageContainsSL (W.baseChange ℚ) p → W.c₄.natAbs ^ 3 ≤ M ∧ W.Δ.natAbs ≤ M

def ExplicitExceptionalJRadicalBound : Prop := ExceptionalJDenominatorRadicalBound baseHeightConstant

def NumberFieldAbcImpliesExceptionalBounds : Prop :=
  ∀ A : ℕ → ℕ → ℕ, HeightConductorBoundFamily A → ExceptionalJConductorHeightBound (exceptionalJHeightConstant A) ∧
    UniformJHeightBound2 (linearHeightBound A) ∧
    ExceptionalJPolynomialBound (exceptionalJCoefficientBound A) ∧ ExceptionalJCardinalityBound (exceptionalJCountBound A)

def NumberFieldAbcImpliesIntegralBounds : Prop :=
  ∀ A : ℕ → ℕ → ℕ, HeightConductorBoundFamily A →
    ExceptionalIntegralInvariantBound (rationalInvariantBound A) ∧ LargeRadicalGaloisImageBound (rationalInvariantBound A + 1)

def NaturalAbcImpliesLargeRadicalImage : Prop :=
  ∀ K : ℕ → ℕ, NaturalAbcBound K → LargeRadicalGaloisImageBound (naturalAbcRadicalThreshold K)

def ComputableHeightBounds : Prop :=
  Computable invariantPowerThreshold ∧ ∀ A : ℕ → ℕ → ℕ, Computable₂ A → Computable (exceptionalJHeightConstant A) ∧
    Computable₂ (linearHeightBound A) ∧ Computable₂ (exceptionalJCoefficientBound A) ∧
    Computable₂ (exceptionalJCountBound A)

end ArithmeticResults.EllipticArithmetic
