/- Reading edition
States counting bounds for dyadic quadruples with fixed sum and sum of cubes, an eighth
moment bound for cubic exponential sums, and reductions linking them.
-/

module
public import P.Arithmetic.E.EighthMomentForCubicWeylSums
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting
open MeasureTheory ArithmeticCore.V.Vojta

def dyadicCubicCountBound (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def eighthMomentIntegralBound (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def EpsilonCountBound : Prop := ∀ K : ℕ → ℕ, dyadicCubicCountBound K → cubicSystemCountBound fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def IteratedIntegralForm : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖cubicWeylSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def LiftSeventhPowerBound : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def CubicMomentGrowthBound : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → dyadicCubicCountBound G → eighthMomentIntegralBound G'

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
