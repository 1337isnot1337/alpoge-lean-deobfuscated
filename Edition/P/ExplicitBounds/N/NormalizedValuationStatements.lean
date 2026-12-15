/- Reading edition
States integrality, multiplicativity and boundedness of normalised prime valuations in
number fields, plus an integer approximation lemma, existence of auxiliary integers with
prescribed valuations, and a logarithmic bound on prime supports.
-/

import P.ExplicitBounds.W.WittLiftsAndLocalTowerCriteria

noncomputable section

namespace ArithBounds.ExponentStages

open NumberField

def invariantValuationIntegral : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Construction6.FinitePlace3 L) (q : ℕ)
    (y : L), Construction6.LiesAbovePrime w q → (∀ h, Construction6.isInInertia w h → h y = y) →
    ∃ n : ℤ, Construction6.normalizedOrder w q y = n

def normalizedValuationBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : Construction6.FinitePlace3 L) (q : ℕ) (v : ℤ) (y y' : L),
    Construction6.LiesAbovePrime w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |Construction6.normalizedOrder w q y| ≤ padicValInt q v

def normalizedValuationLaws : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : Construction6.FinitePlace3 L) (q : ℕ),
    Construction6.LiesAbovePrime w q →
    (∀ a : ℚ, a ≠ 0 → Construction6.normalizedOrder w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      Construction6.normalizedOrder w q (y * y') =
        Construction6.normalizedOrder w q y + Construction6.normalizedOrder w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ Construction6.normalizedOrder w q y) ∧
      (w.valuation L y = 1 ↔ Construction6.normalizedOrder w q y = 0)

def integerApproximationExists : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def auxiliaryIntegersExist : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (exponent13 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → exponent13 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = ArithmeticCore.integerLogHeight v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * ArithmeticCore.integerLogHeight v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = exponent13 q

def primeSupportLogBound : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ ArithmeticCore.integerLogHeight v / A + ArithmeticCore.integerLogHeight E + δ ^ 2

end ArithBounds.ExponentStages
