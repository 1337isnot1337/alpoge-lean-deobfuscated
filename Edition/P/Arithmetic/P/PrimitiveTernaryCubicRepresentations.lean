/- Reading edition
States a bound on primitive small representations of an integer by the ternary cubic form
and reduces dyadic cubic counts to it using a divisor bound.
-/

module
public import P.Arithmetic.C.CubicVinogradovEighthMomentStatements
public import P.Arithmetic.T.TernaryCubicFormDivisibilityFacts
public import P.Arithmetic.D.DivisorCountPowerBoundStatement

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

def primitiveTernaryCountBound (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ ternaryCubicForm s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def SumCubeFiberBound : Prop := ∀ K : ℕ → ℕ, primitiveTernaryCountBound K →
  dyadicCubicCountBound fun n => 8 * divisorBoundConstant n * K (2 * n + 1)

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
