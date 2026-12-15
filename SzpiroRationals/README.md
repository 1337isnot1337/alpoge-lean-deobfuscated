# A bound for the invariants of a minimal Weierstrass equation from integer abc

Original mathematics by Alpöge, Anonymous and Claude, project 10. The [teaching proof](../SzpiroRationals.lean)
imports Mathlib and [`RationalAbc/Reduction.lean`](../RationalAbc/Reduction.lean). It translates four
steps of `SzpiroConjecture` part B and their composition. The four steps take the abc
inequality as a hypothesis. A separate [application](#use-the-published-abc-proof) supplies it. The
[guide to the statement](../Guides/SzpiroConjecture.md#from-integer-abc-to-a-bound-for-all-three-invariants)
places these steps in the source proof. A [separate comparison](#the-conductor-comparison)
relates the weighted radical used here to the conductor defined in the source (`P.M72228`). Its
identification with the conductor of the statement is not translated. No declaration of the
comparison uses abc. It takes three local facts about Tate forms as hypotheses. The
[conductor bound](#the-bound-in-terms-of-the-conductor) uses this comparison and the abc
inequality to control all three invariants. Two more files
[bound the Tamagawa product](#the-tamagawa-product-in-terms-of-the-conductor) by the conductor
under the same hypotheses and a bound for the Tamagawa product by the number of divisors of `|Δ|`.
Five further files [bound `faltingsHeightInt`](#faltingsheightint-in-terms-of-the-conductor) by
the conductor under the abc inequality and the comparison. One more file proves
[the three bounds together](#the-three-bounds-together), as the source does, under the abc
inequality, the comparison and the bound for the Tamagawa product.

For an integral Weierstrass equation `W`, write `c₄`, `c₆` and `Δ` for its invariants, so that
`c₄³ − c₆² = 1728 Δ`. For integers `x` and `k`, `weightedRadical x k` is the product over primes
`p ∣ k` of `p²` if `p ∣ x` and of `p` otherwise. The curve version is
`curveWeightedRadical W = weightedRadical c₄ Δ`.

## The result

[`explicitInvariantPowerBound_of_abc`](../SzpiroRationals.lean#L34-L37), the composition in `P.M75345`,
lines 16–19 (`w636706`), assumes `0 < ε`, `ε < 1/5`,
`1 ≤ K` and the abc inequality `c ≤ K · rad(abc)^(1+ε)` for coprime positive `a + b = c`
(`NaturalInequalityAt ε K`). For every integral `W` with `Δ ≠ 0` that is globally minimal, it proves

    max(|c₄|³, c₆², 1728 |Δ|) ≤ 6¹² · (K · (36 · curveWeightedRadical W)^(1+ε))^(6/(1−5ε)).

Globally minimal means that no integral equation obtained from `W` by a rational change of
variables has a discriminant of smaller absolute value (`IsGloballyMinimal`).

[`explicitInvariantPowerBound_of_abcInequality`](../SzpiroRationals.lean#L43-L50) is not a source declaration. It assumes the rational
abc statement [`AbcInequality`](../RationalAbc/Reduction.lean#L29). It gives the same bound with
`ε = 1/(n+1)` and `K = tower 3 (12n + 90)` for every `n ≥ 5`. `AbcInequality` provides only these
pairs, and `n ≥ 5` is what makes `ε < 1/5`. For `n = 5`, `ε = 1/6`, the exponent `6/(1−5ε)` is 36
and the weighted radical appears with exponent `36 · 7/6 = 42`.

## Use the published abc proof

[Apply the verified rational abc theorem](CheckFromPublishedAbc.lean) to the four steps.
Lean first checks by `rfl` that the published statement and the teaching hypothesis
agree, including the radical, exponent and tower. Then
[`AbcProof.published_result`](../Edition/Statements/AbcInequalityRationalsProved.lean)
supplies the hypothesis. The resulting `SzpiroRationals.explicitInvariantPowerBound`
takes only `n` and a proof of `5 ≤ n`. In particular, `n = 5` gives the exponent 42 above
without assuming abc. The conclusion still uses the weighted radical. Passing to
the conductor requires a separate comparison.

After [setting up the reading library](../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py SzpiroRationals
```

This builds the complete rational abc dependency tree and audits the axioms
of both the conditional and the applied theorem. For a smaller replay of the
four steps with abc as an input, use the source comparison below.

## The four steps

| Step | Source | Teaching proof | Statement |
| --- | --- | --- | --- |
| 1 | P.M86726, lines 36–55, `w751923` | [`gcdScaledAbcBound_of_abc`](GcdScaledAbc.lean#L50) | `AbcBoundImpliesGcdScaledBound` |
| 2 | P.M72165, lines 184–268, `w282376` | [`primitiveRadicalPowerBound_of_gcdScaledAbc`](PrimitivePairs.lean#L218) | `GcdScaledAbcImpliesRadicalPowerBound` |
| 3 | P.M15763, lines 42–61, `w065003` | [`minimalModelCommonScaleBound`](MinimalScale.lean#L57) | `MinimalModelCommonScaleBound` |
| 4 | P.M63382, lines 49–108, `w913522` | [`invariantPowerBound_of_radicalPowerBound`](InvariantBound.lean#L76) | `RadicalPowerImpliesInvariantPower` |

The statements are the definitions of `P.M44073`, lines 11–19, 120–125, 138–144 and 149–159,
in [Basic.lean](Basic.lean). The radical and the abc inequality of `P.M71087`, lines 10–13, are the
existing `naturalRadical` and `NaturalInequalityAt`.

1. Under `NaturalInequalityAt ε K`, for nonzero integers `a + b = c` with `g = gcd(a, b)`, the
   largest of `|a|, |b|, |c|` is at most `K · g · rad(|a/g · b/g · c/g|)^(1+ε)`.
2. Under `0 < ε < 1/5`, `1 ≤ K` and the bound of step 1, take `x³ ≠ y²` such that no prime `p` has
   `p⁴ ∣ x` and `p⁶ ∣ y`. Then `max(|x|³, y², |x³ − y²|)^((1−5ε)/6) ≤ K · weightedRadical x (x³ − y²)^(1+ε)`.
3. For globally minimal `W` with `Δ ≠ 0`, if `u⁴ ∣ c₄` and `u⁶ ∣ c₆` for a positive natural
   number `u`, then `u ≤ 6`.
4. Under `0 < ε < 1/5`, `1 ≤ K`, step 3 and the bound of step 2, the displayed bound holds.

## A worked example

Take `y² = x³ − x`, so `a₄ = −1` and the other coefficients are 0. Then `c₄ = 48`, `c₆ = 0` and
`Δ = 64`. Indeed `48³ − 0² = 110592 = 1728 · 64`. The only prime dividing 64 is 2, and 2 divides 48,
so `curveWeightedRadical W = 2² = 4`.

Step 4 of the proof looks for the largest positive `u ≤ 6` with `u⁴ ∣ 48` and `u⁶ ∣ 0`. Since `48 = 2⁴ · 3`
and `3⁴ = 81 > 48`, this is `u = 2`, with `x = 48/2⁴ = 3` and `y = 0/2⁶ = 0`. No prime `p` has
`p⁴ ∣ 3`, so the pair `(3, 0)` is primitive. Then `x³ − y² = 27` and `2¹² · 27 = 110592 = 1728 · 64`.
The only prime dividing 27 is 3, and 3 divides 3, so `weightedRadical 3 27 = 3² = 9`. This is at most
`36 · 4 = 144`. The three quantities `|c₄|³`, `c₆²`, `1728|Δ|` are `u¹² = 4096` times `|x|³`,
`y²`, `|x³ − y²|`:

    max(48³, 0², 1728 · 64) = 110592 = 2¹² · max(3³, 0², 27).

Since `y = 0`, step 2 uses `x³ ∣ Q⁵` for `Q = 9`. Here `27` divides `9⁵ = 59049`.

Step 1 on `2 + 6 = 8`: `g = 2`, the quotients 1 and 3 are coprime and `1 + 3 = 4`. The product
`1 · 3 · 4 = 12` has radical 6. Under `NaturalInequalityAt ε K`, natural abc gives
`4 ≤ K · 6^(1+ε)`, and multiplying by `g = 2` gives `8 ≤ K · 2 · 6^(1+ε)`.

## The conductor comparison

The statement gives a bound in terms of the conductor. To pass from the weighted
radical to that bound, steps 5 and 6 below follow `P.M15595` and `P.M93117`.
They assume three local facts that the archive derives from Tate’s algorithm.

The three files are not imported by the root module `SzpiroRationals` (file
`SzpiroRationals.lean`), so that the recorded example check of
[`CheckFromPublishedAbc.lean`](CheckFromPublishedAbc.lean) stays valid. They form a chain of
their own: [Conductor.lean](Conductor.lean), [ExponentBounds.lean](ExponentBounds.lean) and
[ConductorComparison.lean](ConductorComparison.lean). To use the comparison, import the module
`SzpiroRationals.ConductorComparison`, the last file of the chain.

**The conductor.** [Conductor.lean](Conductor.lean) translates `P.M72228`, lines 13–78, with the
names of `SzpiroConjecture.Corollaries.ConductorCount`.

* The integral `p`-adic model `W` is in the Tate form `IsTateForm W κ` of a Kodaira symbol `κ`. The
  symbols are `Iₙ`, `II`, `III`, `IV`, `Iₙ*`, `IV*`, `III*` and `II*`, with
  `componentCount` equal to `max n 1`, 1, 2, 3, `n + 5`, 7, 8 and 9. The conditions are
  divisibility and non-divisibility by powers of `p` of the coefficients, of `b₂`, `b₆`, `b₈`,
  `Δ` and `c₄`, of the cubic discriminant `cubicDisc` and of `a₄² − 4a₂a₆`. For `Iₙ`, `pⁿ`
  exactly divides `Δ`, and for `n > 0` also `p ∤ c₄`.
* [`oggValues E`](Conductor.lean#L116-L118) is the set of `f` such that some integral model `W`
  of `E` over `ℚ_[p]` in the Tate form of some `κ` satisfies `f + componentCount κ = v(Δ_W) + 1`.
* [`conductorExponent E`](Conductor.lean#L123) is the least element of `oggValues E` (0 if the
  set is empty).
* [`conductor E`](Conductor.lean#L127-L130) is `∏ᶠ p, p ^ conductorExponent (E over ℚ_[p])`.

**The three hypotheses.** These are in the same file.

* [`OggFormula`](Conductor.lean#L136-L139) (`P.M38960`, lines 64–67): for `E` over `ℚ_[p]`
  with `Δ ≠ 0`, every integral model `W` of `E` in the Tate form of `κ` gives
  `conductorExponent E + componentCount κ = v(Δ_W) + 1`.
* [`TateNormalFormExists`](Conductor.lean#L145-L148) (`P.M47790`, lines 58–60): for globally
  minimal integral `W` with `Δ ≠ 0` and every prime `p`, some change of variables over `ℤ_[p]`
  with `u = 1` puts `W` in the Tate form of some `κ`.
* [`AdditiveDiscValuationBound`](Conductor.lean#L154-L158) (`P.M47790`, lines 62–65): for an
  integral model with `Δ ≠ 0` in the Tate form of a symbol `κ` other than `Iₙ`, `p ∣ c₄` and
  `componentCount κ + 1 ≤ v(Δ) ≤ componentCount κ + 1 + v_p(1728)`.

**Step 5.** [`exponentBounds_of_tateData`](ExponentBounds.lean#L72-L104) (`P.M15595`,
lines 39–71) proves `TateDataImpliesExponentBounds`. Under the three hypotheses, every globally
minimal integral `W` with `Δ ≠ 0` has the bounds
[`MinimalModelConductorExponentBounds`](Conductor.lean#L164-L168) for its exponent `f` at a
prime `p`:

* `f = 0` if `p ∤ Δ`;
* `f = 1` if `p ∣ Δ` and `p ∤ c₄`;
* `2 ≤ f ≤ 2 + v_p(1728)` if `p` divides both.

The change of variables has `u = 1`, so it keeps `Δ` and `c₄`. The Ogg formula then gives
`f = v(Δ) + 1 − componentCount κ`. For `I₀` this is `0 + 1 − 1 = 0`. For `Iₙ` with `n > 0` it
is `n + 1 − n = 1`. Otherwise the additive bound gives `2 ≤ f ≤ 2 + v_p(1728)`.

**Step 6.** [`conductorComparison_of_exponentBounds`](ConductorComparison.lean#L102-L130)
(`P.M93117`, lines 61–89) proves `ExponentBoundsImplyConductorComparison`. Under
`MinimalModelConductorExponentBounds`, every globally minimal integral `W` with `Δ ≠ 0`
satisfies [`WeightedRadicalDividesConductor`](Conductor.lean#L173-L175) and
[`ConductorDividesWeightedRadical`](Conductor.lean#L180-L182). With `N` the conductor of `W` over
`ℚ`, these say

    1 ≤ N,    curveWeightedRadical W ∣ N,    N ∣ 1728 · curveWeightedRadical W.

By [`conductor_eq_prod_primeFactors`](ConductorComparison.lean#L63-L84), `N` is the finite product
of `p ^ f_p` over the primes dividing `Δ`. Both divisibilities hold prime by prime. The extra
factor is `∏ p ^ v_p(1728)`, which divides 1728
([`prod_pow_padicValNat_dvd`](ConductorComparison.lean#L88-L97)).

[`conductorComparison_of_tateData`](ConductorComparison.lean#L137-L140) is not a source
declaration. It composes the two steps with `OggFormula`, `TateNormalFormExists` and
`AdditiveDiscValuationBound` as hypotheses. The source makes the same composition in
`P.M64755`, lines 67–74, after proving the three hypotheses by Tate's algorithm, which is not
translated. The [next section](#the-bound-in-terms-of-the-conductor) replaces the weighted
radical by `N` in the bound of [the result](#the-result).

### Worked examples

Take the curve `y² + y = x³ − x² − 10x − 20`, with coefficients `[0, −1, 1, −10, −20]`. Then
`c₄ = 496`, `c₆ = 20008` and `Δ = −161051 = −11⁵`. Indeed
`496³ − 20008² = −278296128 = 1728 · (−161051)`. The equation is globally minimal: a rational
change of variables with scale `u = a/b` in lowest terms multiplies `Δ` by `b¹²/a¹²`, and the
result is an integer only if `a¹²` divides `11⁵`, that is, `a = ±1`. The only prime dividing `Δ`
is 11, and `496 = 45 · 11 + 1`, so `curveWeightedRadical W = 11`.

Under the three hypotheses, step 5 gives `f₁₁ = 1` and `f_p = 0` for every other prime, so
`conductor_eq_prod_primeFactors` gives `N = 11`. Step 6 gives `11 ∣ N ∣ 1728 · 11 = 19008`. In
the Ogg formula the model is in Tate form `I₅`: `11⁵` exactly divides `Δ` and `11 ∤ c₄`. So
`f₁₁ = 5 + 1 − componentCount I₅ = 5 + 1 − 5 = 1`. That this curve has conductor 11 is the
source's statement `w612590` (`P.M60503`, line 66). It is not proved here.

For `y² = x³ − x`, with `c₄ = 48`, `c₆ = 0` and `Δ = 64 = 2⁶`, the only prime is 2 and
`2 ∣ 48`, so `curveWeightedRadical W = 2² = 4`. This equation is also globally minimal, since
`a¹²` must divide `2⁶`. Under the three hypotheses, the bounds only give
`2 ≤ f₂ ≤ 2 + v₂(1728) = 8`, so `4 ∣ N ∣ 1728 · 4 = 6912 = 2⁸ · 27`. They do not determine `f₂`.

## The bound in terms of the conductor

[ConductorBound.lean](ConductorBound.lean) imports the root module and
`SzpiroRationals.ConductorComparison`. The root module does not import it.

[`sizeRoot ε K N`](ConductorBound.lean#L34-L35) (`P.M66928`, lines 14–15) is
`6 · (K · (36 N)^(1+ε))^(1/(2(1−5ε)))`, the same expression as `sizeRoot` in the statement file.
Three lemmas of `P.M75345` describe it.

* [`sizeRoot_mono`](ConductorBound.lean#L39-L47) (lines 21–30): for `0 < ε < 1/5` and
  `1 ≤ K`, `a ≤ b` implies `sizeRoot ε K a ≤ sizeRoot ε K b`.
* [`sizeRoot_pos`](ConductorBound.lean#L51-L56) (lines 32–38): for `1 ≤ K` and `1 ≤ a`,
  `0 < sizeRoot ε K a`.
* [`sizeRoot_pow_twelve`](ConductorBound.lean#L61-L70) (lines 40–49): for `ε < 1/5` and
  `1 ≤ K`, `sizeRoot ε K a ^ 12 = 6¹² · (K · (36 a)^(1+ε))^(6/(1−5ε))`, the right side of
  [the result](#the-result) with `a` in place of the weighted radical.

[`invariantBound_of_abc_of_conductor`](ConductorBound.lean#L78-L89) assumes
`WeightedRadicalDividesConductor`, `0 < ε`, `ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`.
For every globally minimal integral `W` with `Δ ≠ 0` and every `N` equal to
`conductor (W.baseChange ℚ)`, it proves

    max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12 = 6¹² · (K · (36 N)^(1+ε))^(6/(1−5ε)).

The comparison gives `1 ≤ N` and `curveWeightedRadical W ∣ N`, so
`1 ≤ curveWeightedRadical W ≤ N`. By `sizeRoot_pow_twelve`, the bound of
[the result](#the-result) is `sizeRoot ε K (curveWeightedRadical W) ^ 12`, and `sizeRoot_pos` and
`sizeRoot_mono` give `sizeRoot ε K (curveWeightedRadical W) ^ 12 ≤ sizeRoot ε K N ^ 12`.

This theorem is adapted. In the source, `P.M75345`, lines 63–97, `w689739` proves three
conclusions under the comparison and a bound for the Tamagawa product (`w093067`). Lines 65–75
prove the first one and do not use the Tamagawa bound, so the adaptation drops that hypothesis
and the other two conclusions. Its hypotheses keep the order of the source. The comparison stays
a hypothesis. Under `OggFormula`, `TateNormalFormExists` and `AdditiveDiscValuationBound`,
`(conductorComparison_of_tateData hOgg hTate hAdd).1` provides it. An
[example](ConductorBound.lean#L93-L99) at the end of the file states the bound under these three
hypotheses and abc, with `conductor (W.baseChange ℚ)` in place of `N`.

The first conclusion is the part of `w689739` that the published statement uses.
`P.M04824`, lines 15–25, specializes all three conclusions through `w322033` (lines 9–10), which
applies `w190578` (`P.M56423`, lines 9–11), which applies `w689739`. Then
`Statements.SzpiroConjectureProvedB`, lines 70–78 in the numbering of the archive, takes the
first projection `.1` to obtain `OverRationals`. This reading does not prove `OverRationals`.
The three local hypotheses, abc and the identification of `conductor` with the conductor of the
statement remain separate.

**For `[0, −1, 1, −10, −20]`.** Take the curve of the [worked examples](#worked-examples), with
`max(|c₄|³, c₆², 1728 |Δ|) = max(122023936, 400320064, 278296128) = c₆² = 400320064`. Assume
`0 < ε < 1/5`, `1 ≤ K`, `NaturalInequalityAt ε K` and the three local hypotheses. Then
`conductorComparison_of_tateData` gives the comparison, and the worked example above argues
that the equation is globally minimal and that `N = 11` under the same three hypotheses (both in
this guide, not in Lean). So the theorem gives

    400320064 ≤ sizeRoot ε K 11 ^ 12 = 6¹² · (K · 396^(1+ε))^(6/(1−5ε)).

For `ε = 1/6` the right side is `6¹² · K³⁶ · 396⁴²`. Here `N` equals the weighted radical, so this
is the bound of [the result](#the-result). It shows only the shape of the bound: for every
`N ≥ 1`, `1 ≤ K` and `0 < ε < 1/5` the right side is at least `6¹² = 2176782336`, which already
exceeds `400320064`. For `y² = x³ − x`, globally minimal by the argument above, and under the
same hypotheses, the comparison gives `1 ≤ N` and `4 ∣ N`, hence `4 ≤ N` and
`sizeRoot ε K 4 ≤ sizeRoot ε K N`: the bound in terms of `N` is at most as strong as the one with
the weighted radical 4.

## The Tamagawa product in terms of the conductor

[DivisorCount.lean](DivisorCount.lean) imports only Mathlib.
[TamagawaBound.lean](TamagawaBound.lean) imports it and `SzpiroRationals.ConductorBound`. The
root module imports neither.

**The divisor bound.** Write `d(n)` for the number of divisors of `n`.
[`DivisorCountBound`](DivisorCount.lean#L98-L99) (`P.M22359`, lines 85–86) says that for every
natural number `k ≥ 1` and every natural number `n`,

    d(n) ≤ (2k)^(2^k) · n^(1/k).

[`divisorCountBound`](DivisorCount.lean#L103-L135) (`P.M47223`, lines 72–104) proves it. For
`n ≥ 1`, write `n = ∏ p^(e_p)`, so that `d(n) = ∏ (e_p + 1)`.
[`primeFactor_succ_le`](DivisorCount.lean#L66-L93) (lines 43–70) bounds each factor: for `k ≥ 1`,
a prime `p` and a natural number `e`, `e + 1 ≤ 2k · (p^e)^(1/k)` if `p < 2^k`, and
`e + 1 ≤ (p^e)^(1/k)` otherwise. The product of the `(p^(e_p))^(1/k)` is `n^(1/k)`, and at most
`2^k` primes are less than `2^k`, so the factors `2k` contribute at most `(2k)^(2^k)`. The first
case of `primeFactor_succ_le` applies the first of the following lemmas with `r = 2^(1/k)`, and
the third, which follows from the second. Here `1 < r` and `k ≥ 1`:

* [`succ_le_max_mul_pow`](DivisorCount.lean#L24-L35) (lines 8–19):
  `e + 1 ≤ max(1, 1/(r − 1)) · r^e`;
* [`one_add_inv_two_mul_le_two_rpow`](DivisorCount.lean#L39-L49) (lines 21–31):
  `1 + 1/(2k) ≤ 2^(1/k)`, from `1/2 < log 2` and `1 + x ≤ eˣ`;
* [`max_one_div_two_rpow_sub_one_le`](DivisorCount.lean#L53-L61) (lines 33–41):
  `max(1, 1/(2^(1/k) − 1)) ≤ 2k`.

For example, take `k = 2` and `n = 3600 = 2⁴ · 3² · 5²`. Then `2^k = 4`, `d(3600) = 5 · 3 · 3 = 45`
and `3600^(1/2) = 60`. The primes 2 and 3 are less than 4 and 5 is not, so the three factors give
`5 ≤ 4 · (2⁴)^(1/2) = 16`, `3 ≤ 4 · (3²)^(1/2) = 12` and `3 ≤ (5²)^(1/2) = 5`. Their product is
`45 ≤ 16 · 12 · 5 = 960 = 4² · 60`, and `4² ≤ 4⁴ = 256`, so `45 ≤ 256 · 60 = 15360`.

**The Tamagawa product.** [TamagawaBound.lean](TamagawaBound.lean) translates `P.M47790`,
lines 24–41, with the names of `SzpiroConjectureSharp.Corollaries` in
`Statements.SzpiroConjectureSharp` (lines 221–232 in the numbering of the archive). As in the
source, the file opens `Classical`.

* [`nonsingularPoints W`](TamagawaBound.lean#L38-L41), for `W` over `ℤ_[p]`, is the set of points
  of `W` over `ℚ_[p]` consisting of the point at infinity and the affine points `(x, y)` for which
  `‖x‖ ≤ 1`, `‖2y + a₁x + a₃‖ < 1` and `‖a₁y − (3x² + 2a₂x + a₄)‖ < 1` do not all hold.
* [`localIndex W`](TamagawaBound.lean#L46-L47) is the index of the subgroup generated by
  `nonsingularPoints W` (`0` if the index is infinite).
* [`tamagawaProduct W`](TamagawaBound.lean#L52-L55), for `W` over `ℤ`, is
  `∏ᶠ p, localIndex (W over ℤ_[p])` over the primes `p`. Like `∏ᶠ`, it is `1` if infinitely many
  factors differ from `1`.
* [`TamagawaProductBound`](TamagawaBound.lean#L61-L65) (`w093067`) is a hypothesis: for every
  globally minimal integral `W` with `Δ ≠ 0`, `1 ≤ localIndex ≤ max(1, v_p(Δ))` at each prime `p`,
  and `tamagawaProduct W ≤ d(|Δ|)`. The source proves it as `w174176` (`P.M64755`, lines
  108–110). That proof is not translated.

**The bound.** [`tamagawaProduct_le_of_abc_of_conductor`](TamagawaBound.lean#L74-L104) assumes
`WeightedRadicalDividesConductor`, `TamagawaProductBound`, `0 < ε`, `ε < 1/5`, `1 ≤ K` and
`NaturalInequalityAt ε K`. For every globally minimal integral `W` with `Δ ≠ 0`, every `N` equal to
`conductor (W.baseChange ℚ)` and every natural number `k ≥ 1`, it proves

    tamagawaProduct W ≤ (2k)^(2^k) · sizeRoot ε K N ^ (12/k).

The second component of `TamagawaProductBound` gives `tamagawaProduct W ≤ d(|Δ|)`, and
`divisorCountBound` gives `d(|Δ|) ≤ (2k)^(2^k) · |Δ|^(1/k)`. Under the same hypotheses except the
Tamagawa bound, `invariantBound_of_abc_of_conductor` gives
`max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12`, so `|Δ| ≤ 1728 |Δ| ≤ sizeRoot ε K N ^ 12`. Since `0 ≤ sizeRoot ε K N`,
`(sizeRoot ε K N ^ 12)^(1/k) = sizeRoot ε K N ^ (12/k)`.

This theorem is adapted. It is the third of the three conclusions of `w689739` (`P.M75345`,
lines 63–97), proved at lines 80–97 from lines 65–75. The source binds the Tamagawa bound as `hD`
at line 64 and uses it only at line 89, through its second component. The adaptation keeps the
binders of the source in its order and its conclusion is the third conjunct. Lines 65–70 are
re-derived in the proof, and lines 71–75 are the call to `invariantBound_of_abc_of_conductor`. It
is checked by the axiom audit only. The second conclusion is adapted
[below](#faltingsheightint-in-terms-of-the-conductor). This reading does not prove the sharp
statement `OverRationals` of `Statements.SzpiroConjectureSharp` (lines 241–247 in the numbering
of the archive), which uses `tamagawaProduct`.

**For `[0, −1, 1, −10, −20]`.** With `Δ = −11⁵`, `|Δ| = 161051` has the six divisors `1`, `11`,
`121`, `1331`, `14641` and `161051`. The [worked examples](#worked-examples) argue that the equation
is globally minimal (in this guide, not in Lean). So `TamagawaProductBound`, a hypothesis, gives
`tamagawaProduct W ≤ 6`. With `k = 1` the divisor bound gives only `6 ≤ 2² · 161051 = 644204`.
The source states that `tamagawaProduct W = 5` (`w546309`, `P.M47790`, lines 98–100). That is not
proved here.

## `faltingsHeightInt` in terms of the conductor

Five files adapt the second conclusion of `w689739` and translate what it uses. None is imported
by the root module.

* [CurveArea.lean](CurveArea.lean) imports `Basic.lean` and translates nine definitions of
  `P.M22568`.
* [CubicIntegrability.lean](CubicIntegrability.lean),
  [CurveAreaLowerBound.lean](CurveAreaLowerBound.lean) and
  [FaltingsHeightIntBound.lean](FaltingsHeightIntBound.lean) import it and translate all of
  `P.M45237`, `P.M21472` and `P.M16585`.
* [AnalyticBound.lean](AnalyticBound.lean) imports these three and `ConductorBound.lean`.

**The definitions** (`P.M22568`). The first three have the names of
`SzpiroConjectureSharp.Corollaries` in `Statements.SzpiroConjectureSharp` (lines 89–90, 92 and
94–95 in the numbering of the archive). `Statements.SzpiroConjectureSharpProvedQ` proves by `rfl`
that they equal the source definitions (lines 20, 22 and 24).

* [`twoCubic W x`](CurveArea.lean#L27-L28) (lines 10–11) is `4x³ + b₂x² + 2b₄x + b₆` for `W` over
  a commutative ring `R` and `x : R`.
* [`curveArea W`](CurveArea.lean#L33) (line 13) is `2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹` for `W` over
  `ℂ`. By the convention of `∫` it is `0` when the integrand is not integrable.
* [`faltingsHeightInt W`](CurveArea.lean#L41-L42) (lines 25–26) is
  `-(1/2) * log (curveArea W')` for `W` over `ℤ`, where `W'` is `W` mapped to `ℂ`.
* [`invariantMax W`](CurveArea.lean#L37) (line 23) is `max (‖c₄‖³) (‖c₆‖²)` for `W` over `ℂ`.

The other five are statements:

* [`CurveAreaIntegrable`](CurveArea.lean#L57-L58) (lines 89–90): for every `W` over `ℂ` with
  `Δ ≠ 0`, `x ↦ ‖twoCubic W x‖⁻¹` is `Integrable`.
* [`CurveAreaLowerBound`](CurveArea.lean#L62-L63) (lines 92–93): for every such `W`,
  `invariantMax W ^ (-1/6) ≤ curveArea W`.
* [`IntegrableImpliesCurveAreaLowerBound`](CurveArea.lean#L67) (line 95): the first implies the
  second.
* [`AbcImpliesFaltingsHeightIntBound`](CurveArea.lean#L49-L53) (lines 81–85): for `0 < ε < 1/5`,
  `1 ≤ K` and `NaturalInequalityAt ε K`, every globally minimal integral `W` with `Δ ≠ 0`
  satisfies

      faltingsHeightInt W ≤ log 6 + (log K + (1 + ε) log (36 Q)) / (2 (1 − 5ε)),

  where `Q = curveWeightedRadical W`.
* [`CurveAreaBoundImpliesFaltingsHeightIntBound`](CurveArea.lean#L73-L77) (lines 187–188):
  `CurveAreaLowerBound`, together with `ExplicitInvariantPowerBound ε K` for all `ε` and `K` as
  above, implies `AbcImpliesFaltingsHeightIntBound`.

**The three proofs.**

* [`curveAreaIntegrable`](CubicIntegrability.lean#L128-L174) (`P.M45237`, lines 96–142) proves
  `CurveAreaIntegrable`. For `Δ ≠ 0`,
  [`twoCubic_eq_four_mul_roots`](CubicIntegrability.lean#L31-L49) (lines 10–28) writes
  `twoCubic W t = 4 (t − x)(t − y)(t − z)` with `x`, `y`, `z` pairwise distinct.
  [`inv_norm_cubic_le_sum`](CubicIntegrability.lean#L54-L80) (lines 30–56) bounds
  `‖(t − x)(t − y)(t − z)‖⁻¹` by `‖(x − y)(x − z)‖⁻¹ ‖t − x‖⁻¹` plus the two similar terms.
  [`inv_norm_four_mul_cubic_le`](CubicIntegrability.lean#L85-L111) (lines 58–84) gives
  `‖4 (t − x)(t − y)(t − z)‖⁻¹ ≤ 16 (1 + ‖t‖)^(-3)` when `1 + 2 (‖x‖ + ‖y‖ + ‖z‖) < ‖t‖`.
  [`integrable_indicator_inv_norm`](CubicIntegrability.lean#L116-L124) (lines 86–94) shows that
  `‖t‖⁻¹`, cut off outside a closed ball about `0`, is `Integrable` on `ℂ`. Together they bound
  `‖twoCubic W t‖⁻¹` by a sum of integrable functions.
* [`curveAreaLowerBound_of_integrable`](CurveAreaLowerBound.lean#L78-L124) (`P.M21472`, lines
  50–96) proves `IntegrableImpliesCurveAreaLowerBound`. With `R = invariantMax W ^ (1/6)`,
  [`norm_twoCubic_le_on_ball`](CurveAreaLowerBound.lean#L56-L74) (lines 30–48) gives
  `‖twoCubic W x‖ ≤ 5R³` on the open ball of radius `R` about `−b₂/12`. That lemma uses
  [`twoCubic_shift`](CurveAreaLowerBound.lean#L31-L34) (lines 10–13):
  `twoCubic W (u − b₂/12) = 4u³ − (c₄/12) u − c₆/216`.
  [`twoCubic_ne_zero_ae`](CurveAreaLowerBound.lean#L38-L51) (lines 15–28) shows that
  `twoCubic W x ≠ 0` for almost every `x`. The integral of `‖twoCubic W x‖⁻¹` over `ℂ` is at
  least its integral over the ball, which is at least `π R² · (5R³)⁻¹ = (π/5) R⁻¹`. So
  `curveArea W ≥ (2π/5) R⁻¹`, and this is at least `R⁻¹ = invariantMax W ^ (-1/6)` because
  `π > 3`.
* [`faltingsHeightIntBound_of_curveAreaBound`](FaltingsHeightIntBound.lean#L66-L104) (`P.M16585`,
  lines 40–77) proves `CurveAreaBoundImpliesFaltingsHeightIntBound`. For integral `W` with
  `Δ ≠ 0` and `W'` its image over `ℂ`,
  [`invariantMax_map`](FaltingsHeightIntBound.lean#L28-L31) (lines 10–13) identifies
  `invariantMax W'` with `max(|c₄|³, c₆²)`, and
  [`discriminant_le_two_mul_max`](FaltingsHeightIntBound.lean#L35-L46) (lines 15–26) shows
  `1728 |Δ| ≤ 2 max(|c₄|³, c₆²)`, so this maximum is positive. Under `CurveAreaLowerBound`,
  [`faltingsHeightInt_le_log_invariantMax`](FaltingsHeightIntBound.lean#L51-L62) (lines 28–38)
  gives `faltingsHeightInt W ≤ (1/12) log (invariantMax W')`. For `0 < ε < 1/5`, `1 ≤ K`,
  `NaturalInequalityAt ε K` and globally minimal `W`, the assumed
  [`ExplicitInvariantPowerBound ε K`](Basic.lean#L83-L86) bounds the larger expression
  `max(max(|c₄|³, c₆²), 1728|Δ|)` by `6¹² (K (36 Q)^(1+ε))^(6/(1−5ε))`.
  [Projecting to the first term](FaltingsHeightIntBound.lean#L76-L81) gives the same bound for
  `invariantMax W'`. Taking logarithms now gives `AbcImpliesFaltingsHeightIntBound`.

**The composition.** [`faltingsHeightIntBound_of_steps`](AnalyticBound.lean#L34-L41)
(`P.M74488`, lines 54–58) deduces `AbcImpliesFaltingsHeightIntBound` from:

* `CurveAreaIntegrable` and `IntegrableImpliesCurveAreaLowerBound`;
* the statements of the four steps, `AbcBoundImpliesGcdScaledBound`,
  `GcdScaledAbcImpliesRadicalPowerBound`, `MinimalModelCommonScaleBound` and
  `RadicalPowerImpliesInvariantPower`;
* `CurveAreaBoundImpliesFaltingsHeightIntBound`.

[`abcImpliesFaltingsHeightIntBound`](AnalyticBound.lean#L45-L49) (`P.M74234`, lines 58–60)
applies it to the proofs of these statements, so `AbcImpliesFaltingsHeightIntBound` holds. That
statement keeps `NaturalInequalityAt ε K` among its hypotheses.

**The logarithm of the size root.** [`log_sizeRoot`](AnalyticBound.lean#L54-L64) (`P.M75345`,
lines 51–61): for `1 ≤ K` and a natural number `a ≥ 1`,

    log (sizeRoot ε K a) = log 6 + (log K + (1 + ε) log (36 a)) / (2 (1 − 5ε)).

This identity holds for every real `ε`. At `ε = 1/5` Lean defines division by zero to
give zero, so the power in `sizeRoot` is zero and both sides reduce to `log 6`.
The height bound below needs the strict inequality `ε < 1/5`.

For example, take `ε = 1/6`, `K = 1` and `a = 1`. Then `1 + ε = 7/6` and
`2 (1 − 5ε) = 2 · 1/6 = 1/3`, so the exponent in `sizeRoot` is `1/(1/3) = 3`. Thus
`sizeRoot (1/6) 1 1 = 6 · (36^(7/6))³ = 6 · 36^(7/2) = 6 · 6⁷ = 6⁸ = 1679616`. On the right side,
`log 1 = 0` and `(7/6) log 36 = (7/3) log 6`, and dividing by `1/3` gives `7 log 6`. So both sides
equal `8 log 6`.

**The bound.** [`faltingsHeightInt_le_log_sizeRoot`](AnalyticBound.lean#L72-L84) assumes
`WeightedRadicalDividesConductor`, `0 < ε`, `ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`. For
every globally minimal integral `W` with `Δ ≠ 0` and every `N` equal to
`conductor (W.baseChange ℚ)`, it proves

    faltingsHeightInt W ≤ log (sizeRoot ε K N).

The comparison gives `1 ≤ curveWeightedRadical W ≤ N`. `abcImpliesFaltingsHeightIntBound` bounds
`faltingsHeightInt W` by the right side of `log_sizeRoot` at `a = curveWeightedRadical W`, that is
by `log (sizeRoot ε K (curveWeightedRadical W))`. Then `sizeRoot_pos` and `sizeRoot_mono` give
`log (sizeRoot ε K (curveWeightedRadical W)) ≤ log (sizeRoot ε K N)`.

This theorem is adapted. It is the second of the three conclusions of `w689739` (`P.M75345`,
lines 63–97), proved at lines 77–79 from lines 65–69, which are re-derived in the proof. The source
binds the Tamagawa bound as `hD` at line 64 and uses it only at line 89, so it is not a hypothesis
here. The other hypotheses are those of line 64 in the source order. The theorem is checked by
the axiom audit only. This reading does not prove the sharp statement `OverRationals` of
`Statements.SzpiroConjectureSharp` (lines 241–247 in the numbering of the archive).

## The three bounds together

[ThreeConductorBounds.lean](ThreeConductorBounds.lean) imports `TamagawaBound.lean` and
`AnalyticBound.lean`. The root module does not import it.

[`AbcImpliesConductorBounds`](ThreeConductorBounds.lean#L31-L36) (`P.M47790`, lines 43–48) says:
for `0 < ε`, `ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`, every globally minimal integral `W`
with `Δ ≠ 0` and every `N` equal to `conductor (W.baseChange ℚ)` satisfy

    max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12,
    faltingsHeightInt W ≤ log (sizeRoot ε K N),
    tamagawaProduct W ≤ (2k)^(2^k) · sizeRoot ε K N ^ (12/k)   for every k ≥ 1.

[`ComparisonAndTamagawaBoundImplyConductorBounds`](ThreeConductorBounds.lean#L41-L42)
(`P.M17286`, line 8) says that `WeightedRadicalDividesConductor` and `TamagawaProductBound` imply
it. [`comparisonAndTamagawaBoundImplyConductorBounds`](ThreeConductorBounds.lean#L46-L81)
(`P.M75345`, lines 63–97, `w689739`) proves this implication. Its proof is the source proof, line
for line. So the conjunction assumes the comparison, the Tamagawa bound, and the abc inequality at
`(ε, K)` with `0 < ε < 1/5` and `1 ≤ K`, and its `N` is `conductor (W.baseChange ℚ)` as defined in
`P.M72228`.

The three adapted theorems above take the hypotheses of line 64 in the same order.
`tamagawaProduct_le_of_abc_of_conductor` keeps the Tamagawa bound;
`invariantBound_of_abc_of_conductor` and `faltingsHeightInt_le_log_sizeRoot` omit it. Their
conclusions are the three conjuncts.

* From the conjunction, `.2.2` gives `tamagawaProduct_le_of_abc_of_conductor` with the same
  hypotheses. `.1` and `.2.1` give the other two only under `TamagawaProductBound` in addition,
  which they do not assume and which is not proved here (the source proves it as `w174176`,
  `P.M64755`, lines 108–110).
* Conversely, under `WeightedRadicalDividesConductor` and `TamagawaProductBound`, the three
  adapted theorems give the conjunction by `⟨_, _, _⟩`.

Not part of this reading:

* `w190578` (`P.M56423`, lines 9–11), which applies `w689739` to the comparison and the Tamagawa
  bound;
* `w322033` (`P.M04824`, lines 9–10), which supplies them from their source proofs `w137817` and
  `w174176`;
* `w066376` (`P.M04824`, lines 15–25), which specializes `ε` and `K`;
* the proofs of `w093067`, of the comparison and of the three local facts about Tate forms
  (`OggFormula`, `TateNormalFormExists`, `AdditiveDiscValuationBound`);
* the identification of `conductor` with the conductor of the statement;
* `Statements.SzpiroConjectureProvedB` (lines 70–78) and `Statements.SzpiroConjectureSharpProvedQ`
  (lines 82–92).

The conjunction does not prove `OverRationals` of `Statements.SzpiroConjectureSharp` (lines
241–247 in the numbering of the archive).

## Replay from the repository root

```sh
lake exe cache get
python3 scripts/check_szpiro.py ARCHIVE_DIR
```

`ARCHIVE_DIR` contains `Arithmetic_part10of14.tar.gz`. The replay imports all of Mathlib because
`P.M07174` does. The script compiles the six files of the four steps, the three conductor
files, `ConductorBound.lean`, `DivisorCount.lean`, `TamagawaBound.lean`, the five files of
the `faltingsHeightInt` section and `ThreeConductorBounds.lean` with `lake env lean`, as for
[LogGrowth](../LogGrowth/README.md), and checks that every theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. It stops if a Lean file of the reading, other than the
`Check*.lean` example checks, which `scripts/check_examples.py` handles, is missing from that
list; it looks at `SzpiroRationals.lean` and the files directly in `SzpiroRationals/`, not in
subfolders. After checking all twenty-five source files against the inventory, it replays:

1. the eight source files `P.M07174`, `P.M71087`, `P.M24050`, `P.M44073`, `P.M86726`, `P.M72165`,
   `P.M15763` and `P.M63382`;
2. lines 14–15 of `P.M66928`;
3. lines 10–11, 13, 23, 25–26, 81–85, 89–90, 92–93, 95 and 187–188 of `P.M22568`;
4. lines 13–78 of `P.M72228`;
5. lines 16–22, 24–41, 43–48 and 58–65 of `P.M47790` (line 47 uses `w217776` of `P.M22568`);
6. line 8 of `P.M17286`;
7. lines 64–67 of `P.M38960`;
8. lines 55–64 of `P.M60503`;
9. lines 85–86 of `P.M22359`;
10. lines 54–58 of `P.M74488`;
11. the six source files `P.M15595`, `P.M93117`, `P.M47223`, `P.M45237`, `P.M21472` and
    `P.M16585`;
12. lines 58–60 of `P.M74234`, which use theorems of the last three;
13. the source file `P.M75345`, which uses `w022911` of `P.M74234`.

Each excerpt is replayed in the namespace and with the open commands of its module. Line 9 of
`P.M38960` also opens `w387988.w304991`, and line 11 of `P.M66928` also opens
`w439130.w759970`. These namespaces are not part of this replay, and the replayed lines do not
use them.

The Kodaira symbols are an inductive type, so a second declaration in the replay would be a
different type. The script checks `P.M72228`, lines 13–21, against `KodairaSymbol` twice.

* As text: after renaming the type and its eight constructors, the source lines must equal the
  whole reading declaration. The reading declaration runs through blank lines up to the next line
  at column 0, which must start a comment, and it must directly follow its range comment and a
  one-line docstring. So a constructor after a blank line, a `deriving` clause, or an attribute or
  modifier on the header or on the docstring line is rejected. `Conductor.lean` may not contain
  any `attribute`, `deriving` or `instance` command or any `@[…]`.
* In Lean: the source lines are replayed verbatim as `OriginalKodaira.w594332`. Lean then
  checks that the two declared inductives have the same type, numbers of parameters and indices,
  universe parameters and flags (recursive, reflexive, nested, unsafe, not mutual), and the same
  eight constructors in the same order, each with the same type once `OriginalKodaira.w594332` is
  replaced by `KodairaSymbol`.

The rest of the replay declares `w594332` as an abbreviation of `KodairaSymbol` and uses the
reading names of the constructors in the source text, written with a leading dot
(`| w316087 n` becomes `| .typeI n`).

The comparison has a limit. Lean elaborates the selected source passages
after importing the teaching modules. An instance or attribute from an import
can affect both sides in the same way. Agreement in that shared environment
alone cannot establish that elaboration in the original project was identical.
The text check only guards the inductive declaration and the specified words
in `Conductor.lean`.

Lean compares 109 of the 110 rows of the
[declaration map](../data/szpiro-rationals.tsv) with `Meta.isDefEq`: 50 definitions by type and
value, and 59 theorems by type. `Meta.isDefEq` ignores whether a binder is explicit or implicit,
so the script also compares these annotations along the binders that both types write out. The
110th row, the inductive, is established by the comparison of the two inductive declarations
described above. The map covers every
declaration of `P.M86726`, `P.M72165`, `P.M15763`, `P.M63382`, `P.M15595`, `P.M93117`,
`P.M47223`, `P.M45237`, `P.M21472`, `P.M16585` and `P.M75345`.
Without `ARCHIVE_DIR` the script checks the map against the teaching proof and runs the axiom
audit. The five compositions that are not source declarations,
`explicitInvariantPowerBound_of_abcInequality`, `conductorComparison_of_tateData`,
`invariantBound_of_abc_of_conductor`, `tamagawaProduct_le_of_abc_of_conductor` and
`faltingsHeightInt_le_log_sizeRoot`, are checked by the axiom audit only. Outside comments, every
`theorem` or `lemma` command of the compiled files that begins its line, after indentation,
attributes written on the same line and the modifiers `private`, `protected`, `nonrec` and
`public`, must name one of these five or a row: its name, qualified by the namespaces opened
with `namespace` (or written with `_root_.`), must be the full name of the row. The coverage
check reads the text line by line. It does not recognize a declaration made with another
keyword, such as `def` or `instance`; a `theorem` that does not begin its line, for example after
`open … in` on the same line; one whose name is on a later line than the keyword; one preceded
on its line by an attribute containing `]`; anything after a string literal containing `/-`; or
a `private` theorem that has the full name of an audited theorem of a later file. Such a
declaration is not in the axiom audit. `noncomputable section`, `mutual` and an `end` closing two
namespaces at once are not understood and stop the script.

The script also rejects a compiled file whose compilation reports that a declaration uses
`sorry` (or `sorryAx`, as under `pp.explicit`). This covers examples and declarations that the
coverage check does not see, and it relies on the compiler's warning. A compiled file cannot
switch that warning off: before compiling, the script rejects a file that mentions `warn.sorry`
or a `pp.` option outside comments. This scan reads the text in the same way as the coverage
check, so it does not see such an option after a string literal containing `/-`.

The private lemmas of the source are public here so that their types can be compared.
Every declaration of `P.M75345` is translated, `w689739` (lines 63–97) as
`comparisonAndTamagawaBoundImplyConductorBounds`, and
`invariantBound_of_abc_of_conductor`, `faltingsHeightInt_le_log_sizeRoot` and
`tamagawaProduct_le_of_abc_of_conductor` adapt its three conclusions. Not part of this draft
are the proof of the Tamagawa bound `w093067`, the proofs of the three local hypotheses
(Tate's algorithm), the identification of `conductor` with the conductor of the statement
(`Statements.SzpiroConjectureProvedB`, lines 29–68), the sharp statement and part A.
