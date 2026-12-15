/- Reading edition
Defines avoidance of small prime squares, gaps between consecutive survivors of this sieve
and explicit constants involving factorials and bounded sums over gap lengths.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions
public import P.Arithmetic.C.ConsecutiveProductRadicalBound

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def gapBaseConstant (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def gapMomentPowerBase (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def gapMomentFactor (k : ℕ) : ℕ := 2 * gapMomentPowerBase k ^ k + 5 * (1200 * k) ^ k

def avoidsSmallPrimeSquares (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def isSievedGap (z g m : ℕ) : Prop :=
  avoidsSmallPrimeSquares z m ∧ avoidsSmallPrimeSquares z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ avoidsSmallPrimeSquares z (m + i)

def gapErrorTerm (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def gapCutoff (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * gapMomentFactor (a + 2)) * (j + 1) + 1

def gapMomentConstant (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * gapBaseConstant c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (gapCutoff a j + 1),
      gapErrorTerm g (2 * (j + 1) * gapCutoff a j ^ (a + 1))

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
