# How many interpolation nodes suffice to copy a color?

Take two vertices with two colors, numbered 0 and 1. At every nonzero
entry of a tensor $T$, suppose the two colors agree. We want a third
vertex to record their common color. The construction in project 11
uses a diagonal with **nine** possible symbols. The same local weights
work with **four**.

More generally let $S$ be a nonempty set of vertices, $q$ a vertex
outside it and $M>0$ the number of colors. Give each vertex an extra
index. The [target](Proof.lean#L102) keeps the entry of $T$ exactly when

* the extra index $h$ at $q$ equals every color on $S$, and
* the extra indices on $S$ all agree with one another.

The common extra index on $S$ need not equal $h$. The input to the
construction is $T$ times a diagonal with $N$ symbols on $S\cup\{q\}$.
[The proof](Proof.lean#L109) allows every $N\ge |S|M$, including the
original $2|S|M+1$. This reduces the finite alphabet size and leaves
the limiting valuation bound unchanged.

## Which powers need interpolation?

Set $D=(|S|-1)M$ and $e=2MD+M^2$. A degeneration asks for zero
coefficients below $e$ and the target at $e$. Higher coefficients are free.
At a nonzero entry write $\tau$ for the common color on $S$. The
[selector polynomial](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L47-L57)
$Q$ has coefficient 1 at $D$ if the extra indices on $S$ agree and 0
otherwise.

Expand $Q$ one monomial at a time in the
[local weights](../../Edition/P/Auxiliary/P/PolynomialDiagonalCoefficientExtraction.lean#L56-L75).
For its term of degree $w$, the power of the sample node is $t=\tau+w$.
We read coefficient $k=h+D$ from each Lagrange basis polynomial.
The power of the separate polynomial variable $X$ is

$$
(M-h)^2+\tau(M+2D+M-\tau)+2(M-\tau)w
= e+(h-\tau)^2+2(M-\tau)(t-k).
$$

Since $\tau<M$, any $t>k$ puts the term [above degree $e$](Proof.lean#L34).
For the remaining terms, $t\le k<D+M=|S|M\le N$. Thus the
[interpolation identity](Proof.lean#L8) applies to every term we need.
It kills all but $t=k$. The square then forces $h=\tau$ at degree $e$,
so $w=D$ and the [two tests](Proof.lean#L82) follow.

The local maps are fixed before choosing $T$. At a zero entry the
coefficient is already zero, so the proof only uses color agreement on
the support. Outside $S\cup\{q\}$ each map keeps the original coordinate
and pads the new coordinate with zero.

## Why three nodes fail in the example

For $M=2$, $|S|=2$ and $h=\tau=1$, we have $D=2$, $e=12$ and $k=3$.
With three nodes all basis polynomials have degree two. Every weight
at $q$ is zero, even for an entry that should survive. With both auxiliary
indices equal to 1, the
[coefficient of $X^{12}$](Check.lean#L23-L48) is 0 with three nodes and 1
with four. In general, choosing $h=M-1$ requires reading
coefficient $D+M-1$. [The same obstruction](Proof.lean#L71) applies to
any smaller alphabet for these weights. Other constructions might differ.

## Source and replay

Adapted from project 11 of Alpöge, Anonymous and Claude. The line
numbers below refer to the original files. The links open the reading edition.

| Original passage | Coded declarations | Change |
| --- | --- | --- |
| [P.M36926 61–97](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L67-L103) | `w572821`, `w963588` | Interpolate one coefficient and remove the degree bound on $Q$ for $h,\tau<M$. |
| [P.M52881 72–92](../../Edition/P/Auxiliary/P/PolynomialDiagonalCoefficientExtraction.lean#L77-L97) | `w061046` | Use the smaller alphabet in the indicator. |
| [P.M86327 41–57](../../Edition/P/Auxiliary/T/TensorDegenerationAndColorConstraints.lean#L49-L66) | `w426217`, `w553637` | Keep the target and generalize the sample count. |

[Check.lean](Check.lean) compares the target definition by definitional
equality, derives both original theorem types by specialization, checks
the full entry at three and four nodes and audits axioms and dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/SampledColors
```
