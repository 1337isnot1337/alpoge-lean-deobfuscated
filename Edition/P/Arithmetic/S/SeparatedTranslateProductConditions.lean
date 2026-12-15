/- Reading edition
States separability, degree, evaluation and coefficient bounds for products of polynomial
translates and formulates a condition excluding three separated exceptional values in
short intervals.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def windowExponent (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def SeparatedTranslateProductSeparable : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((shiftedProduct f S).map (Int.castRingHom ℚ)).Separable

def TranslateProductDegree : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (shiftedProduct f S).natDegree = S.card * f.natDegree

def TranslateProductEval : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (shiftedProduct f S).eval m = ∏ s ∈ S, f.eval (m + s)

def TranslateProductCoeffHeightBound : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((shiftedProduct f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def HomogenizationAtOne : Prop := ∀ (g : ℤ[X]) (a : ℤ), ArithmeticResults.homogenizedEval2 g a 1 = g.eval a

def RadicalProductPrimeSquareBound : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    StatementData.abcRadical (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def NoThreeLargeSquareValues : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    LogRadicalHeightBound2 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((shiftedProduct f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ windowExponent f.natDegree A →
      ¬ (hasLargePrimeSquareDivisor f m ∧ hasLargePrimeSquareDivisor f (m + s) ∧ hasLargePrimeSquareDivisor f (m + t))

end ArithmeticCore.PolynomialValues2
