# A bound for the invariants of a minimal Weierstrass equation from integer abc

Original mathematics by Alpöge, Anonymous and Claude, project 10. The [teaching proof](../SzpiroRationals.lean)
imports Mathlib and [`RationalAbc/Reduction.lean`](../RationalAbc/Reduction.lean). It translates four
steps of `SzpiroConjecture` part B and their composition. The four steps take the abc
inequality as a hypothesis. A separate [application](#use-the-published-abc-proof) supplies it. The
[guide to the statement](../Guides/SzpiroConjecture.md#from-integer-abc-to-a-bound-for-all-three-invariants)
places these steps in the source proof. A [separate comparison](#the-conductor-comparison)
relates the weighted radical used here to the conductor defined in the source (`P.M72228`). Its
identification with the conductor of the statement is not translated. No declaration of the
comparison uses abc. It takes three local facts about Tate forms as hypotheses.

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

The statement bounds the invariants by the conductor, not by the weighted radical. Three files
translate the source's comparison of the two. As in the source, it does not use Tate's algorithm.
Instead it takes three local facts that the source derives from Tate's algorithm, and these
are hypotheses here. Steps 5 and 6 below continue the numbering of the four steps above.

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
translated. Replacing the weighted radical by `N` in the bound above is done in the rest of
`P.M75345` (line 21 on). That module part is also not translated here.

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

## Replay from the repository root

```sh
lake exe cache get
python3 scripts/check_szpiro.py ARCHIVE_DIR
```

`ARCHIVE_DIR` contains `Arithmetic_part10of14.tar.gz`. The replay imports all of Mathlib because
`P.M07174` does. The script compiles the six files of the four steps and the three conductor
files with `lake env lean`, as for
[LogGrowth](../LogGrowth/README.md), and checks that every theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. After checking all fifteen source files against the
inventory, it replays:

1. the eight source files `P.M07174`, `P.M71087`, `P.M24050`, `P.M44073`, `P.M86726`, `P.M72165`,
   `P.M15763` and `P.M63382`;
2. lines 16–19 of `P.M75345`;
3. lines 13–78 of `P.M72228`;
4. lines 16–22 and 58–65 of `P.M47790`;
5. lines 64–67 of `P.M38960`;
6. lines 55–64 of `P.M60503`;
7. the two source files `P.M15595` and `P.M93117`.

Each excerpt is replayed in the namespace and with the open commands of its module. Line 9 of
`P.M38960` also opens `w387988.w304991`. That namespace is not part of this replay and lines
64–67 do not use it.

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

Neither check covers instances or attributes for `KodairaSymbol` declared in other files, or
added in `Conductor.lean` by a command that uses none of these words (for example `run_cmd` with
`Lean.Meta.addInstance`). These do not change the inductive type itself, and the declarations
that use it are compared in Lean with the source text replayed in the same environment, so such
an instance or attribute acts on both sides alike.

Lean compares 67 of the 68 rows of the
[declaration map](../data/szpiro-rationals.tsv) with `Meta.isDefEq`: 33 definitions by type and
value, and 34 theorems by type. The 68th row, the inductive, is established by the comparison of
the two inductive declarations described above. The map covers every
declaration of `P.M86726`, `P.M72165`, `P.M15763`, `P.M63382`, `P.M15595` and `P.M93117`.
Without `ARCHIVE_DIR` the script checks the map against the teaching proof and runs the axiom
audit.

The private lemmas of the source are public here so that their types can be compared.
Of `P.M75345` only lines 16–19 are translated. The rest of that module (line 21 on) is not part
of this draft. Neither are the proofs of the three local hypotheses (Tate's algorithm), the
identification of `conductor` with the conductor of the statement
(`Statements.SzpiroConjectureProvedB`, lines 29–68), the sharp statement and part A.
