# A bound for the invariants of a minimal Weierstrass equation from integer abc

Original mathematics by Alpöge, Anonymous and Claude, project 10. The [teaching proof](../SzpiroRationals.lean)
imports Mathlib and [`RationalAbc/Reduction.lean`](../RationalAbc/Reduction.lean). It translates four
steps of `SzpiroConjecture` part B and their composition. The four steps take the abc
inequality as a hypothesis. A separate [application](#use-the-published-abc-proof) supplies it. The
[guide to the statement](../Guides/SzpiroConjecture.md#from-integer-abc-to-a-bound-for-all-three-invariants)
places these steps in the source proof.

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

## Replay from the repository root

```sh
lake exe cache get
python3 scripts/check_szpiro.py ARCHIVE_DIR
```

`ARCHIVE_DIR` contains `Arithmetic_part10of14.tar.gz`. The replay imports all of Mathlib because
`P.M07174` does. The script compiles the six files with `lake env lean`, as for
[LogGrowth](../LogGrowth/README.md), and checks that every theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. It then replays the eight source files `P.M07174`,
`P.M71087`, `P.M24050`, `P.M44073`, `P.M86726`, `P.M72165`, `P.M15763` and `P.M63382`, then
lines 16–19 of `P.M75345` in the namespace of that module, after checking all nine files against
the inventory. Lean compares the 37 declarations in the
[declaration map](../data/szpiro-rationals.tsv) with `Meta.isDefEq`: 13 definitions by type and
value, 24 theorems by type. The map covers every declaration of `P.M86726`, `P.M72165`,
`P.M15763` and `P.M63382`. Without
`ARCHIVE_DIR` the script checks the map against the teaching proof and runs the axiom audit.

The private lemmas of the source are public here so that their types can be compared.
Of `P.M75345` only lines 16–19 are translated. The rest of that module (line 21 on) and the
conductor comparison are not part of this draft.
