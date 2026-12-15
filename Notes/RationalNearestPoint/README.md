# Why does a rational polytope have a rational nearest point?

Take the triangle with corners $A=(2,0)$, $B=(0,4)$ and $C=(3,3)$. Its
point nearest the origin is $\beta=\frac45A+\frac15B=(\frac85,\frac45)$. The
coordinates and weights are rational, and so is
$\beta\cdot\beta=\frac{16}5$.

Compactness would give a nearest real point, but the source works over
$\mathbb Q$, where bounded closed sets need not be compact. For comparison,
the function $(x^2-2)^2$, which is convex on $[1,2]$, has no least value at a
rational point of this interval. [A Newton step](Check.lean#L49) from $x$ to
$\frac12(x+2/x)$ always makes it smaller. Squared length avoids this
problem because its nearest points come from linear equations.

## Drop the inequalities first

A point of the triangle is a mixture $aA+bB+cC$ with $a+b+c=1$ and
nonnegative weights. Forget the signs for a moment. The mixtures then
fill the plane, and the one nearest the origin is the origin itself.
Solving gives the weights $(\frac65,\frac35,-\frac45)$. The weight of $C$ is
negative, so this point is outside the triangle.

In general, take the affine span of the corners and let $p$ be the foot of the
perpendicular from the origin. [Orthogonal projection](Proof.lean#L44)
gives $p$, and weights for it, by field operations. If none of these
weights is negative, $p$ lies in the polytope and we are done.

## Otherwise some side is at least as good

By a side we mean the hull of all corners but one. Suppose $p$ has a
negative weight. Start at any point $x$ of the polytope
and walk straight toward $p$. Since $x-p$ is perpendicular to $p$,
[after a fraction](Proof.lean#L69) $t$ of the way the squared length is

$$
p\cdot p+(1-t)^2\lVert x-p\rVert^2.
$$

It never increases for $0\le t\le1$. Stop when the first weight reaches
zero. The others are still nonnegative, so the walk
[has reached a side](Proof.lean#L80).

In the example start at the centroid $(\frac53,\frac73)$. The weight of $C$ falls
from $\frac13$ toward $-\frac45$ and vanishes at $t=\frac5{17}$. The
other two weights are $\frac{10}{17}$ and $\frac7{17}$. The squared length
drops from $\frac{74}9\approx8.22$ to $\frac{1184}{289}\approx4.10$.

Every point is therefore matched by one at least as short on some side.
By induction each side has a nearest point. Here the squared
lengths are $\frac{16}5$ on $AB$, $4$ on $AC$ and $\frac{72}5$ on $BC$.
There are finitely many sides, so [the smallest one](Proof.lean#L122)
is the minimum for the whole triangle.

## Length becomes an inequality at each corner

The source states the result through dot products. Its rational mixture
$\beta$ satisfies

$$
\beta\cdot\beta\le\beta\cdot w_s
\qquad\text{for every corner }w_s.
$$

In the example $\beta\cdot A=\beta\cdot B=\frac{16}5$ and
$\beta\cdot C=\frac{36}5$. If the inequality failed for $w_s$, moving a
fraction $\varepsilon$ of the way to that corner would change the squared length by
$2\varepsilon\,\beta\cdot(w_s-\beta)+\varepsilon^2\lVert w_s-\beta\rVert^2$,
which is [negative for small](Proof.lean#L161) $\varepsilon$.

Conversely, averaging the corner inequalities shows that each $x$ in the hull
satisfies [a stronger bound](Proof.lean#L191)

$$
x\cdot x\ge\beta\cdot\beta+\lVert x-\beta\rVert^2.
$$

So the nearest point is [unique](Proof.lean#L204). Its weights
need not be, for example when two corners coincide.

Rational coordinates matter in
[the next step of the source](../../Edition/P/Varieties/R/RationalWeightSizeTools.lean#L54),
which multiplies $\beta$ by a common denominator to get a vector of natural
numbers. In the example $5\beta=(8,4)$.

## Where are the hypotheses used?

There must be at least one corner, since the weights add to one. Finiteness
makes the induction stop. Projection divides, so the argument works in
a field, and comparing lengths uses its order. No limits appear. The
teaching proof works over every ordered field, with the source's
$\mathbb Q$ as one case. The dot product must also be positive on
nonzero vectors, which holds in any ordered field.

## Source and replay

Adapted from project 01 of Alpöge, Anonymous and Claude, P.M77473.
The original line numbers link to the reading edition.

| Passage | Coded name | Teaching proof |
| --- | --- | --- |
| [8–13](../../Edition/P/Varieties/M/MinimumNormConvexCombination.lean#L14-L19) | `proj` | [`projection`](Proof.lean#L33), over an ordered field. |
| [20–66](../../Edition/P/Varieties/M/MinimumNormConvexCombination.lean#L26-L72) | `v478784` | [`reach_facet`](Proof.lean#L80) does one step of the source's descent. |
| [68–82](../../Edition/P/Varieties/M/MinimumNormConvexCombination.lean#L74-L88) | `v540313` | [`exists_shortest`](Proof.lean#L122) takes the best side by induction. The source takes the least value over all supports. |
| [88–113](../../Edition/P/Varieties/M/MinimumNormConvexCombination.lean#L94-L119) | `w989435` | [`nearest`](Proof.lean#L161). |

[Check.lean](Check.lean) recovers the source theorem at its original
type, checks the triangle and the quartic, and audits axioms and direct
dependencies. The lower bound and uniqueness are added here.

```sh
lake env python3 scripts/check_examples.py Notes/RationalNearestPoint
```
