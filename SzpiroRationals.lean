import SzpiroRationals.Basic
import SzpiroRationals.GcdScaledAbc
import SzpiroRationals.PrimitivePairs
import SzpiroRationals.MinimalScale
import SzpiroRationals.InvariantBound

/-!
# A bound for the invariants of a minimal Weierstrass equation from integer abc

Teaching draft of the arithmetic core of project 10, `SzpiroConjecture` part B: four steps from
the abc inequality for coprime positive integers to a bound for the invariants of a globally
minimal integral Weierstrass equation. The [guide](SzpiroRationals/README.md) explains them.

1. [Signed abc with a gcd factor](SzpiroRationals/GcdScaledAbc.lean), `P.M86726`.
2. [The bound for primitive pairs](SzpiroRationals/PrimitivePairs.lean), `P.M72165`.
3. [Minimality bounds the common scale](SzpiroRationals/MinimalScale.lean), `P.M15763`.
4. [From primitive pairs to the invariants](SzpiroRationals/InvariantBound.lean), `P.M63382`.

The abc inequality remains a hypothesis. Of `P.M75345`, only lines 16–19 are translated, as
`explicitInvariantPowerBound_of_abc`. The rest of that module (line 21 on) and the conductor
comparison are not translated here.

The private theorem of the source is public here so that the checker can compare its type.
-/

namespace SzpiroRationals

open RationalAbcReading

-- Project 10 · P.M75345 · lines 16–19
/-- Under `0 < ε`, `ε < 1/5`, `1 ≤ K` and the natural abc inequality with exponent `1 + ε` and
constant `K`, `ExplicitInvariantPowerBound ε K` holds: its bound is valid for every globally
minimal integral Weierstrass equation with `Δ ≠ 0`. -/
theorem explicitInvariantPowerBound_of_abc {ε K : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5)
    (hK : 1 ≤ K) (habc : NaturalInequalityAt ε K) : ExplicitInvariantPowerBound ε K :=
  invariantPowerBound_of_radicalPowerBound ε K hε hε5 hK minimalModelCommonScaleBound
    (primitiveRadicalPowerBound_of_gcdScaledAbc ε K hε hε5 hK (gcdScaledAbcBound_of_abc ε K habc))

-- Not a source declaration. The source specializes at index `n + 5` in P.M04824, lines 15–25,
-- with a different statement.
/-- Under `AbcInequality`, for every natural number `n ≥ 5`, `ExplicitInvariantPowerBound ε K`
holds with `ε = 1 / (n + 1)` and `K = tower 3 (12 n + 90)`. The restriction `n ≥ 5` gives `ε < 1/5`. -/
theorem explicitInvariantPowerBound_of_abcInequality (h : AbcInequality) (n : ℕ) (hn : 5 ≤ n) :
    ExplicitInvariantPowerBound (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ) := by
  refine explicitInvariantPowerBound_of_abc (by positivity) ?_ ?_ (h n)
  · have : (5 : ℝ) < n + 1 := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact one_div_lt_one_div_of_lt (by norm_num) this
  · exact_mod_cast Nat.one_le_two_pow

end SzpiroRationals
