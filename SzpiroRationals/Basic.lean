import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RationalAbc.Reduction

/-!
# Definitions for the invariant bound of a minimal Weierstrass equation

Reading edition of the definitions in project 10, `P.M44073`, used by the four steps from the
abc inequality for natural numbers to a bound for the invariants of a globally minimal integral
Weierstrass equation.

The radical `w856042` and the abc inequality `w481361` of `P.M71087`, lines 10–13, are the
existing `RationalAbcReading.naturalRadical` and `RationalAbcReading.NaturalInequalityAt`.
-/

namespace SzpiroRationals

open RationalAbcReading

-- Project 10 · P.M44073 · lines 11–11
/-- The product over the primes `p` dividing `k` of `p ^ 2` if `p` divides `x` and of `p`
otherwise. For `k = 0` the product is empty and equals `1`. -/
def weightedRadical (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

-- Project 10 · P.M44073 · lines 13–15
/-- No integral equation related to `W` by a rational change of variables has a discriminant
of smaller absolute value. Mathlib's `WeierstrassCurve.IsMinimal` is the local notion over a
discrete valuation ring and is not used here. -/
def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

-- Project 10 · P.M44073 · lines 17–17
/-- The weighted radical of the discriminant of `W`, squaring the primes that also divide
`c₄`. -/
def curveWeightedRadical (W : WeierstrassCurve ℤ) : ℕ := weightedRadical W.c₄ W.Δ

-- Project 10 · P.M44073 · lines 19–19
/-- No prime `p` has both `p ^ 4 ∣ x` and `p ^ 6 ∣ y`. -/
def IsFourthSixthPrimitive (x y : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

-- Project 10 · P.M44073 · lines 120–123
/-- For nonzero integers `a + b = c` with `g = gcd(a, b)`, the largest of `|a|, |b|, |c|` is at
most `K g rad(|(a / g) (b / g) (c / g)|) ^ (1 + ε)`. -/
def GcdScaledAbcBound (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (naturalRadical ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) *
        (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

-- Project 10 · P.M44073 · lines 125–125
/-- Step 1: the natural abc inequality implies the gcd-scaled bound with the same `ε` and `K`. -/
def AbcBoundImpliesGcdScaledBound : Prop :=
  ∀ ε K : ℝ, NaturalInequalityAt ε K → GcdScaledAbcBound ε K

-- Project 10 · P.M44073 · lines 138–141
/-- For `x ^ 3 ≠ y ^ 2` with no prime `p` such that `p ^ 4 ∣ x` and `p ^ 6 ∣ y`, the largest of
`|x| ^ 3`, `y ^ 2` and `|x ^ 3 - y ^ 2|`, raised to `(1 - 5ε) / 6`, is at most
`K` times the weighted radical of `x ^ 3 - y ^ 2` raised to `1 + ε`. -/
def PrimitiveRadicalPowerBound (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsFourthSixthPrimitive x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (weightedRadical x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

-- Project 10 · P.M44073 · lines 143–144
/-- Step 2: for `0 < ε < 1/5` and `1 ≤ K`, the gcd-scaled bound implies the bound for
primitive pairs with the same `ε` and `K`. -/
def GcdScaledAbcImpliesRadicalPowerBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → GcdScaledAbcBound ε K → PrimitiveRadicalPowerBound ε K

-- Project 10 · P.M44073 · lines 149–151
/-- Step 3: if `W` is globally minimal with `Δ ≠ 0` and `u ^ 4 ∣ c₄`, `u ^ 6 ∣ c₆` for a
positive natural number `u`, then `u ≤ 6`. -/
def MinimalModelCommonScaleBound : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

-- Project 10 · P.M44073 · lines 153–156
/-- For every globally minimal `W` with `Δ ≠ 0`, the largest of `|c₄| ^ 3`, `c₆ ^ 2` and
`1728 |Δ|` is at most `6 ^ 12 (K (36 Q) ^ (1 + ε)) ^ (6 / (1 - 5ε))`, where `Q` is the weighted
radical `curveWeightedRadical W`. -/
def ExplicitInvariantPowerBound (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

-- Project 10 · P.M44073 · lines 158–159
/-- Step 4: for `0 < ε < 1/5` and `1 ≤ K`, the scale bound of step 3 and the bound for
primitive pairs give the bound for the invariants with the same `ε` and `K`. -/
def RadicalPowerImpliesInvariantPower : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → MinimalModelCommonScaleBound →
    PrimitiveRadicalPowerBound ε K → ExplicitInvariantPowerBound ε K

end SzpiroRationals
