/- Reading edition
Defines statements that long runs of non-squarefree integers after m contain shifts
divisible by squares of distinct large primes, and bounds how many squarefree m start such
runs.
-/

module
public import P.Arithmetic.S.SquarefreeSieveGapConstants

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def LongNonsquarefreeRunStructure (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, gapBaseConstant c k ≤ x → gapMomentPowerBase k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def RunStructureFromHyps : Prop :=
  ∀ c : ℕ → ℕ → ℕ, ConsecutiveProductRadicalBound2 c → LargePrimeSquareCoverage → SquarefreeDivisorRadicalBound →
    DenseSubintervalSelection → SmallProductSubsetSelection → LongNonsquarefreeRunStructure c

def LongRunDyadicCountBound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, gapBaseConstant c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (gapMomentFactor k : ℝ) * x / (t : ℝ) ^ k

def DyadicRunCountFromHyps : Prop :=
  ∀ c : ℕ → ℕ → ℕ, LongNonsquarefreeRunStructure c → SquarefreeGapLengthBound → PrimeSquareCongruenceCount →
    ReciprocalSquareTailBound → LongRunDyadicCountBound c

def LongRunCountBound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | gapBaseConstant c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (gapMomentFactor k : ℝ) * N / (t : ℝ) ^ k

def RunCountFromDyadic : Prop := ∀ c : ℕ → ℕ → ℕ, LongRunDyadicCountBound c → LongRunCountBound c

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
