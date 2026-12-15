# Which primes does the cubic count?

For distinct nonzero algebraic integers $a,b$, the [binary form radical](../../Edition/P/NumberFields/U/UniformHeightAndBinaryFormRadicals.lean#L29-L32)
of $XY(X-Y)$ at $(a,b)$ **equals** the [logarithmic radical](../../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L28-L30)
of $a/b$. The [height argument](../../Edition/P/NumberFields/E/ExplicitAbcFromCubicRadicalBounds.lean#L61-L71)
uses only the upper bound. We can see equality one prime at a time.

## A common factor can disappear

Start with $(6,10)$ and scale by 7 to get $(42,70)$. Both pairs give
$3/5$. The cubic product gains a factor of $7^3$. Why does 7 stay out
of the radical while 2 still counts?

| Prime | Orders of $42,70,-28$ | Orders after subtracting the common minimum | Counts? |
| --- | --- | --- | --- |
| 2 | 1, 1, 2 | 0, 0, 1 | Yes |
| 7 | 1, 1, 1 | 0, 0, 0 | No |

[Check.lean](Check.lean) verifies the orders using exact divisibility
(`orders`) and proves invariance under every nonzero common scaling (`scale`).

## The local test

Use multiplicative valuations $x=|a|_v$, $y=|b|_v$, $z=|a-b|_v$.
Write $M=\max(x,y)$. The ultrametric inequality gives $z\le M$.

$$xyz < M^3 \iff x\ne y\ \text{or}\ z\ne y
   \iff |a/b|_v\ne 1\ \text{or}\ |a/b-1|_v\ne 1.$$

For the first equivalence, all three factors are bounded by $M$.
If one is strictly smaller, replace the other two by $M$ to get a
strict upper bound of $M^3$. Otherwise all three equal $M$.
For the second equivalence divide by $y\ne 0$ and use
$a/b-1=(a-b)/b$. Scaling multiplies both sides of the cubic test
by the same positive factor $|c|_v^3$.

[Proof.lean](Proof.lean) proves this test using only Mathlib.
In [Check.lean](Check.lean), `radical_eq` rewrites the indexing predicate
of the sum. Both radicals then add the same log norms and divide by
the same field degree.

The identity of Lean expressions needs only $b\ne 0$. Lean's
`finsum` returns zero when its summand has infinite support.
For the arithmetic interpretation we keep $ab(a-b)\ne 0$.
The lemma `finitePrimes` proves finiteness here. Since $M\le 1$,
every counted prime divides the nonzero cubic product.

## Source and replay

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01, `P.M31345`, namespace `w439130.w906888`.

| Restored declaration | Reading edition | Here |
| --- | --- | --- |
| `w992236` lines 11–20 | [valuation_div_and_div_sub_one](../../Edition/P/NumberFields/B/BinaryCubicRadicalComparison.lean#L16-L25) | Quotient calculation in `detects_iff` |
| `w820677` lines 22–25 | [finite_int_valuation_lt_one](../../Edition/P/NumberFields/B/BinaryCubicRadicalComparison.lean#L27-L30) | Divisor bound in `finitePrimes` |
| `w571976` lines 27–72 | [cubic_radical_le_log_radical](../../Edition/P/NumberFields/B/BinaryCubicRadicalComparison.lean#L32-L77) | `detects_iff` strengthens lines 35–47. `radical_eq` gives `comparison` at the original type. |

The check audits direct proof dependencies and allows only `propext`,
`Classical.choice` and `Quot.sound` as axioms.

```sh
python3 scripts/edition.py --restore project-01 P.M31345
lake env python3 scripts/check_examples.py Notes/CubicRadical
```
