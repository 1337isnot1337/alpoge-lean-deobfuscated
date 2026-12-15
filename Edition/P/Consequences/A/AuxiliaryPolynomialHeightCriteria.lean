/- Reading edition
Formulates bounded auxiliary polynomial constructions with prescribed vanishing along
adapted lifts, together with local evaluation, integer kernel, elimination, and height
estimates.
-/

module
public import P.Consequences.E.ExceptionalPrimeHeightRadicalReductions

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module PowerSeries Matrix

noncomputable def bivariateOfCoeffs3 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ k, MvPolynomial.C (b k) * MvPolynomial.X 0 ^ (k.1 : ℕ) * MvPolynomial.X 1 ^ (k.2 : ℕ)

def VanishesAlongAdaptedLifts (p M : ℕ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧), isSpecialJPrimeSlope p j₀ u →
    IsNormalizedSchwarzianSolution (j₀ : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] B

def HasBoundedIntegerCoeffs (H : ℝ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m, ∃ z : ℤ, B.coeff m = z ∧ |(z : ℝ)| ≤ H

def PositiveOrderSumHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : L) (S : Finset (HeightOneSpectrum (𝓞 L))), x ≠ 0 →
    ∑ w ∈ S, (max (projectiveVanishingOrder w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ Height.logHeight₁ x

def LiftSlopesEqualOrReciprocal : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ : ℤ) (u u' : K), p.Prime →
    isSpecialJPrimeSlope p j₀ u → isSpecialJPrimeSlope p j₀ u' → u' = u ∨ u' * u = 1

def VanishingConditionMatrix : Prop :=
  AdaptedLiftCoefficientFormula → LiftSlopesEqualOrReciprocal → ∀ p D M : ℕ, p.Prime → hugePrimeThreshold ≤ p → D ≤ 10 ^ 9 →
    M ≤ 10 ^ 16 → ∃ A : Matrix (Fin (4 * M)) (Fin (D + 1) × Fin (D + 1)) ℤ,
      (∀ i k, |(A i k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧ ∀ b : Fin (D + 1) × Fin (D + 1) → ℚ,
        (A.map (Int.cast : ℤ → ℚ)) *ᵥ b = 0 ↔ VanishesAlongAdaptedLifts p M (bivariateOfCoeffs3 D b)

def SmallAuxiliaryPolynomialExists : Prop :=
  AdaptedLiftCoefficientFormula → LiftSlopesEqualOrReciprocal → VanishingConditionMatrix → ∀ p : ℕ, p.Prime → hugePrimeThreshold ≤ p →
    ∃ B : MvPolynomial (Fin 2) ℚ, B ≠ 0 ∧ (∀ i, B.degreeOf i < 10 ^ 5) ∧
      HasBoundedIntegerCoeffs ((p : ℝ) ^ 10 ^ 11) B ∧ VanishesAlongAdaptedLifts p (10 ^ 9) B

def LocalEvaluationOfFormalVanishing : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (B : MvPolynomial (Fin 2) ℚ) (H : ℝ) (M : ℕ) (j₀ : ℤ) (φ : L⟦X⟧) (x y : L),
    HasBoundedIntegerCoeffs H B →
    (X : L⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : L) + X, C (j₀ : L) + φ] B →
    (∀ μ, w.valuation L (coeff μ φ) ≤ 1) → w.valuation L (x - j₀) < 1 →
    (∀ μ, w.valuation L (y - j₀ - (trunc μ φ).eval (x - j₀)) ≤ w.valuation L (x - j₀) ^ μ) →
      w.valuation L (MvPolynomial.aeval ![x, y] B) ≤ w.valuation L (x - j₀) ^ M

def BoundedIntegerKernelSpanning : Prop :=
  ∀ (R : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (Fin R) ι ℤ) (H : ℝ), 1 ≤ H →
    (∀ i k, |(A i k : ℝ)| ≤ H) → ∃ s : Finset (ι → ℤ),
      (∀ v ∈ s, A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ ((R + 1) * H) ^ R) ∧
      ∀ b : ι → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ b = 0 →
        b ∈ Submodule.span ℚ ((fun v : ι → ℤ => fun k => (v k : ℚ)) '' (s : Set (ι → ℤ)))

def CoprimeVanishingPolynomialExists : Prop :=
  AdaptedLiftCoefficientFormula → AdaptedLiftLowDegreeNonvanishing → AdaptedLiftContactOrderCriterion → LiftSlopesEqualOrReciprocal → VanishingConditionMatrix →
    ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → hugePrimeThreshold ≤ p → B ≠ 0 →
      (∀ i, B.degreeOf i < 10 ^ 5) → ∃ b,
        VanishesAlongAdaptedLifts p (3 * 10 ^ 15) (bivariateOfCoeffs3 (2 * 10 ^ 8) b) ∧
          IsRelPrime (bivariateOfCoeffs3 (2 * 10 ^ 8) b) B

def BoundedCoprimeAuxiliaryExists : Prop :=
  AdaptedLiftCoefficientFormula → AdaptedLiftLowDegreeNonvanishing → AdaptedLiftContactOrderCriterion → LiftSlopesEqualOrReciprocal → VanishingConditionMatrix → BoundedIntegerKernelSpanning →
    CoprimeVanishingPolynomialExists → ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → hugePrimeThreshold ≤ p →
      B ≠ 0 → (∀ i, B.degreeOf i < 10 ^ 5) → ∃ A : MvPolynomial (Fin 2) ℚ,
        (∀ i, A.degreeOf i ≤ 2 * 10 ^ 8) ∧ HasBoundedIntegerCoeffs ((p : ℝ) ^ 10 ^ 33) A ∧
          VanishesAlongAdaptedLifts p (3 * 10 ^ 15) A ∧ IsRelPrime A B

def HeightBoundOfPolynomialRoot : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : Polynomial ℤ) (x : L), f ≠ 0 →
    Polynomial.aeval x f = 0 → ht x ≤ log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

def BoundedBivariateElimination : Prop :=
  ∀ (A B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ), 1 ≤ H → IsRelPrime A B →
    (∀ i, A.degreeOf i ≤ D) → (∀ i, B.degreeOf i ≤ D) → HasBoundedIntegerCoeffs H A →
    HasBoundedIntegerCoeffs H B → ∃ f : Polynomial ℤ, f ≠ 0 ∧
      (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ≤ (4 * (D + 1) ^ 2 * H) ^ (2 * D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : K), MvPolynomial.aeval ![x, y] A = 0 →
        MvPolynomial.aeval ![x, y] B = 0 → Polynomial.aeval x f = 0

def PolynomialEvalHeightBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ) (x y : L),
    1 ≤ H → (∀ i, B.degreeOf i ≤ D) → HasBoundedIntegerCoeffs H B →
      ht (MvPolynomial.aeval ![x, y] B) ≤ Real.log H + 2 * Real.log (D + 1) + D * (ht x + ht y)

def HeightBoundOfAuxiliaryPolynomials : Prop :=
  TorsionInvariantHeightBound → AdaptedLiftCoefficientFormula → AdaptedLiftLowDegreeNonvanishing → AdaptedLiftContactOrderCriterion → InertialTorsionInvariantExpansion →
    PositiveOrderSumHeightBound → LiftSlopesEqualOrReciprocal → VanishingConditionMatrix → SmallAuxiliaryPolynomialExists → LocalEvaluationOfFormalVanishing →
    BoundedIntegerKernelSpanning → CoprimeVanishingPolynomialExists → BoundedCoprimeAuxiliaryExists → HeightBoundOfPolynomialRoot → BoundedBivariateElimination → PolynomialEvalHeightBound →
      TorsionLineInertiaOrderBound

end ArithmeticResults
