# Where can a very good rational approximation occur?

Fix an integer polynomial $f$ of degree at least two, irreducible over
$\mathbb Q$, and a real root $\alpha$. Given $\varepsilon>0$, consider
integer pairs $(x,y)$ satisfying

$$
y>0,\qquad |\alpha-x/y|\le y^{-2-\varepsilon}.
$$

The [published statement](../../Edition/Statements/EffectiveRoth.lean)
uses the discrete exponents $2+1/(n+1)$. We can use **any** index with
$1/(n+1)\le\varepsilon$. For instance, when $\varepsilon=1/4$, take $n=3$.

## Turn a lower bound into a box

In [Bounds.lean](Bounds.lean), let $L$ be `logCutoff f n`, the published
threshold for $\log y$, and set $B=\exp L$.

1. **Bound the denominator.** Since $y\ge 1$, the approximation error
   is at most $y^{-2-1/(n+1)}$. If $y\ge B$, effective Roth gives a
   **strictly larger** lower bound. This contradiction proves $y<B$.
   The strict inequality in the source is why equality in the definition
   of an exceptional pair causes no trouble.
2. **Bound the numerator.** The error is at most one. The triangle
   inequality gives $|x/y|\le |\alpha|+1$, hence
   $|x|\le (|\alpha|+1)y$.
3. **Round outwards.** Put $M=\lceil(|\alpha|+1)B\rceil$.
   Every exceptional pair lies in the finite integer box
   $[-M,M]\times[1,\lceil B\rceil]$. In Lean the product order makes
   this a single `Set.Icc`. No coprimality hypothesis is needed.

The box can be enormous. The proof establishes finiteness without
enumerating its elements.

## What Lean checks

The argument in `Bounds.lean` takes `EffectiveRoth.Statement` as a
hypothesis. [Check.lean](Check.lean) supplies the [renamed proof in
project 11](../../Edition/Statements/EffectiveRothProved.lean), giving
`RothExceptions.effective_box` and `RothExceptions.finite_exceptions`.
It also checks the axioms used by these two theorems and their four
supporting lemmas against `propext`, `Classical.choice`, and `Quot.sound`.

Run `lake env python3 scripts/check_examples.py Notes/RothExceptions`
from the repository root. The first run needs all imports of the
project 11 proof. Use `--plan` to preview the targets.

This example derives a consequence of the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)
by Alpöge, Anonymous and Claude. See the [guide to effective Roth](../../Guides/EffectiveRoth.md)
for the proof behind the threshold.
