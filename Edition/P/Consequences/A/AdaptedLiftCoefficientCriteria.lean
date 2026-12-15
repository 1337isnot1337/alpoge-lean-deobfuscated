/- Reading edition
Defines universal polynomial formulas for adapted lift coefficients at j = 0 or 1728,
factorial denominator and coefficient bounds, and their joint implication for the
coefficient formula.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndSpecialJEstimates

@[expose] public section

namespace ArithmeticResults

open PowerSeries

def AdaptedLiftUniversalPolynomials : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ p : ℕ → Polynomial ℚ, (∀ n, (p n).natDegree ≤ n) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (IsNormalizedSchwarzianSolution (j₀ : K) u φ ↔ ∀ n, coeff n φ = Polynomial.aeval u (p n))

def AdaptedLiftPolynomialSizeBounds : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ → Polynomial ℚ), j₀ = 0 ∨ j₀ = 1728 → (∀ n, (p n).natDegree ≤ n) →
    (∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      IsNormalizedSchwarzianSolution (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) →
    ∀ n, ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
        (((6 * (3 * n + 1).factorial : ℕ) : ℚ) ^ (100 * n)) • p n ∧
      ∀ i, (Q.coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)

def AdaptedLiftCoefficientReduction : Prop := AdaptedLiftUniversalPolynomials → AdaptedLiftPolynomialSizeBounds → AdaptedLiftCoefficientFormula

end ArithmeticResults
