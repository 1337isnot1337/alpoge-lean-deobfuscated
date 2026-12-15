/- Reading edition
Defines explicit bounds for factorial equations, non-Wieferich primes, Fibonacci divisors
and large prime factors, then assembles them from arithmetic estimates and reduction
hypotheses.
-/

module
public import P.Consequences.A.AbcCorollariesAndEffectiveBounds

@[expose] public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries
open StatementData

def polynomialErrorBound (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def factorialIndexBound (K d M : ℕ) : ℕ :=
  polynomialErrorBound d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * polynomialErrorBound d M ^ 9) ^ d)

def largePrimeThreshold2 (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def FactorialEquationBound (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def NonWieferichCountBound (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def FibonacciSimplePrimeBound (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def LargePrimeFactorBound (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def EffectiveArithmeticBounds (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, FactorialEquationBound (e + 2) (factorialIndexBound (K (2 * e + 3)) (e + 2))) ∧
    NonWieferichCountBound (84 + 24 * Nat.log 2 (K 23)) ∧
    FibonacciSimplePrimeBound (80 + 8 * Nat.log 2 (K 5)) ∧
    LargePrimeFactorBound (largePrimeThreshold2 (K 1))

def FactorialGrowthBound : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def PolynomialPowerApproximation : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (polynomialErrorBound (e + 2) M : ℤ) * |x| ^ e

def PolynomialEvaluationBounds : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def FactorialEquationReduction : Prop :=
  FactorialGrowthBound → PolynomialPowerApproximation → PolynomialEvaluationBounds → ∀ e K : ℕ,
    ShiftedPowerFactorialBoundAt (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      FactorialEquationBound (e + 2) (factorialIndexBound K (e + 2))

def NonWieferichCountReduction : Prop :=
  ∀ K : ℕ, PowerMinusOnePowerfulPartBoundAt (1 / (((23 : ℕ) : ℝ) + 1)) K → NonWieferichCountBound (84 + 24 * Nat.log 2 K)

def FibonacciSimplePrimeReduction : Prop :=
  ∀ K : ℕ, FibonacciRadicalInequalityAt (1 / (((5 : ℕ) : ℝ) + 1)) K → FibonacciSimplePrimeBound (80 + 8 * Nat.log 2 K)

def DivisorCountPowerBound2 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def LargePrimeFactorReduction : Prop :=
  DivisorCountPowerBound2 → ∀ K : ℕ, ShiftedPowerRadicalInequalityAt (1 / (((1 : ℕ) : ℝ) + 1)) K →
    LargePrimeFactorBound (largePrimeThreshold2 K)

theorem effective_bounds_of_reductions (hG : FactorialGrowthBound) (hD : PolynomialPowerApproximation) (hV : PolynomialEvaluationBounds)
    (hF : FactorialEquationReduction) (hW : NonWieferichCountReduction) (hFiniteFibre : FibonacciSimplePrimeReduction)
    (hτ : DivisorCountPowerBound2) (hL : LargePrimeFactorReduction) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : EffectiveArithmeticBounds K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : IntegerAbcInequalityAt (1 / ((n : ℝ) + 1)) (K n) :=
    integer_abc_of_natural_abc naturalRadical_properties _ _ (hpos n) (hK n)
  have hBase4 (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (factorial_bound_of_triple_bound naturalRadical_properties natural_radical_le_four_pow_of_smooth _ _ (hpos _) (hcf _)),
    hW _ (powerful_part_bound_of_natural_abc naturalRadical_properties radical_pow_le_of_multiplicity _ _ (hpos _) (hBase4 _) (hK _)),
    hFiniteFibre _ (fibonacci_bound_of_integer_abc naturalRadical_properties fibonacci_lucas_square_identity _ _ (hpos _) (hcf _)),
    hL hτ _ (shifted_power_bound_of_integer_abc naturalRadical_properties _ _ (hpos _) (hcf _))⟩

end ArithmeticResults.EffectiveArithmeticCorollaries
