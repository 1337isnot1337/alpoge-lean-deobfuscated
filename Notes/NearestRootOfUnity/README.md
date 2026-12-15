# If xⁿ is close to 1, how close is x to a root of unity?

Take $x=7$ and $n=2$. Then $7^2-1=48$ is divisible by $2^4$. The square
roots of 1 are $1$ and $-1$, and

$$
48=(7-1)(7+1)=6\cdot 8.
$$

The four factors of 2 are split between the two roots. The nearer root is $-1$,
with $7-(-1)=8=2^3$. One power of 2 went to the other root. It could not
take more, because 1 and $-1$ differ by 2.

## The nearest root takes almost everything

Let $z$ be a primitive $n$-th root of unity and write $|\cdot|$ for a
multiplicative valuation, so that high divisibility means small value. Then

$$
x^n-1=(x-1)(x-z)\cdots(x-z^{n-1}).
$$

Choose $j$ so that $z^j$ is nearest to $x$. For any other root $z^i$, the
ultrametric inequality gives

$$
|z^j-z^i|\le\max(|x-z^j|,|x-z^i|)=|x-z^i| .
$$

So no other factor can be smaller than the distance between the two roots.
Multiply over all $i\ne j$:

$$
|x-z^j|\prod_{i\ne j}|z^j-z^i|\ \le\ |x^n-1| .
$$

This is [the inequality for a nearest point](Proof.lean#L12). It holds for
any finite family of points, not just roots of unity.

## Why the loss is at most the size of n

The product of the differences is the derivative of $X^n-1$ at $z^j$:

$$
\prod_{i\ne j}(z^j-z^i)=n\,z^{j(n-1)} .
$$

A root of unity has value 1, so the product has value $|n|$. Therefore

$$
|x-z^j|\,|n|\ \le\ |x^n-1|.
$$

For instance, among the fourth roots of unity in $\mathbb Z[i]$ the differences
from 1 are $1-i$, $2$ and $1+i$. They contain the prime $1+i$ to the powers
1, 2 and 1. The total is 4, and $4=-(1+i)^4$.

For a maximal ideal $\mathfrak p$ in the ring of integers of a number field, let
$m$ be the exponent of $\mathfrak p$ in the ideal $(n)$. If
$x^n\equiv 1$ modulo $\mathfrak p^k$, then $x\equiv z^j$ modulo
$\mathfrak p^{k-m}$ for some $j$. This is [the source statement](Proof.lean#L44).

## What to notice in the hypotheses

**There is no loss when $\mathfrak p$ does not divide $n$.** In that case $m=0$, and $x$
agrees with a root of unity modulo the full power $\mathfrak p^k$.

**The loss cannot be removed in general.** For $n=2$ and $k\ge 3$ take
$x=2^{k-1}-1$. Then $x^2-1=2^k(2^{k-2}-1)$ is divisible by $2^k$, but
neither $x-1$ nor $x+1$ is. [Lean checks this family](Check.lean#L15).

**The ring must contain all $n$-th roots of unity.** The proof uses the full
factorization of $x^n-1$. In $\mathbb Z$ the only cube root of 1 is 1, and
$2^3\equiv 1$ modulo 7, but $2\not\equiv 1$ modulo 7.
[Lean checks this too](Check.lean#L33).

**The condition $m\le k$ is not needed.** The source assumes it. If $m>k$ the
exponent $k-m$ is zero in the natural numbers, and every difference lies
in $\mathfrak p^0$.

The proof with a valuation also avoids a separate case. The source counts
exponents, so it treats $x^n=1$ first, where the exponent of $x^n-1$
is infinite. Here that value is simply 0.

The source goes on to [bound the number of solutions of $x^n=1$ modulo $\mathfrak p^k$](../../Edition/P/Analytic/N/NthRootsModuloPrimePowerCount.lean#L20-L24).
That bound is not part of this note.

## Source and replay

Adapted from project zeros of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M42620 15–58](../../Edition/P/Analytic/V/ValuationAndRootsOfUnityApproximation.lean#L20-L63) | `w413905`, `w396835`, `w524106`, `w725183` | Exponents of ideals. Replaced by the valuation of $\mathfrak p$ from Mathlib. |
| [P.M42620 60–98](../../Edition/P/Analytic/V/ValuationAndRootsOfUnityApproximation.lean#L65-L103) | `w140690` | [The nearest root](Proof.lean#L24) and [the statement for ideals](Proof.lean#L44). |
| [P.M43638 12–44](../../Edition/P/Analytic/P/PrimitiveRootProductIdentities.lean#L17-L49) | `w710736` | Imported identities for the two products. |

[Check.lean](Check.lean) compares the final theorem type with the source by
definitional equality, checks the numbers above, and audits axioms and direct
dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/NearestRootOfUnity
```
