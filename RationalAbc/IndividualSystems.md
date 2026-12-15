# Why one geometric level admits a lift

[The assembly argument](LevelAssembly.md) starts with one global lift for each
level and coordinate. This chapter follows P.M28597 in project 11 of
Alpöge–Anonymous–Claude. It explains how to obtain those inputs from a
quantitative estimate indexed by the **order** $k$, together with a family
of compatible local systems. The estimate is required at $k=j+1$ for
$j\in\operatorname{Fin}(n)$, so its largest order is $n$.

## What the scale assumptions buy

Write $m=\operatorname{orderCutoff}(2000,n)$ for the [order cutoff](Growth.lean), $b=84n+94+m$ and $C=530b$.
The [scale range](LiftScales.lean#L24-L39) assumes $0<n$ and

$$
10^6(m+1)^3\le t,\qquad t^C\le J,\qquad 5(2\log J+4)^n\le\sqrt t.
$$

A candidate level $l$ lies in $[t^b/2,t^b]$. In particular
$t^{b-1}\le l$ and $l^{530}\le J$. The admissibility condition of
P.M78262 lines 26–30 uses accuracy exponent 6. Its exponent inequality
is $84(n+1)+9\le b-1$, which follows directly from the choice of $b$.
[These checks](LiftScales.lean#L67-L100) also give $\log J\le t$.
P.M50171 lines 24–31 use a principal filter, so the bounds there apply
at every point of its defining set. The size parameter $t$ in this
specialization need not equal $\log J$.

Define $D=\lceil J^{10(n+4)+20}\rceil$ and $\Delta=\log D$.
[Rounding the denominator](LiftScales.lean#L103-L146) gives
$20\le\Delta\le(10(n+4)+21)t$. Thus the lower bound $Ct\le z$
at the assembly step implies $10\Delta\le z$. For any prime
$J^{10}\le p\le2J^{10}$, we also have $7\le p$ and $2\le l\le p/2$.
These are the numerical conditions for the local construction in
P.M62188 lines 107–110.

## Why the residue test can be met

For every $z\ge\Delta$, one has
$2p^n J^5\le(2J^{10})^{n+3}J^{20}\le D\le e^z$.
The [box-to-residue comparison](ResidueTests.lean#L22-L69) combines
two errors. The law of the integer sample differs from the box law by
at most $J^{-5}$ on every event. Taking remainders cannot increase that
discrepancy. The incomplete block at the edge of the box costs at most
$2p^n/e^z\le J^{-5}$. Coupling therefore provides a uniform residue $E$
with mismatch probability at most $2J^{-5}\le J^{-4}$.
This is the conclusion used from P.M84161 lines 204–220, here proved for
the actual prime exponent 10.

The good-prime test in P.M40786 lines 60–64 applies to **every** eligible
$E$ and every common finite support. The
[finite mismatch equivalence](ResidueTests.lean#L74-L114) shows that a
count on any such support is the probability on the whole space. In the
other direction the two local maps always admit a common support.
The existence of one eligible $E$ above explains why this universal
test is useful. Existence alone would be insufficient to prove the test.

## Converting the order estimate

Put $B=2\log J+4$, $u=t^{-5}/\sqrt t$, $\eta=t^{-2}$, and
$\sigma=(1+3/\sqrt t)\,\operatorname{lo}(\eta,l)\log((1+\eta/2)/(1-\eta/4))$.
[The quantitative hypothesis](LevelAdmissibility.lean#L49-L70) bounds
the exceptional fraction and local distance by $(5B^k-4)u$. It bounds
the degree by $\sigma k z+(2B^k-1)l^{256}$.
For $k\le n$ one has $5B^k\le\sqrt t$. The
[error and degree calculations](LiftScales.lean#L44-L64) then give
$(5B^k-4)u\le t^{-5}$ and $(2B^k-1)l^{256}\le t^{530b}$.
The single-lift distance budget is $2t^{-5}$, leaving slack.

[The endpoint argument](LevelAdmissibility.lean#L24-L40) also matters.
At radius $t+1$ the filtration equals the top at $-(t+1)$ and the bottom
strictly above $t+1$. Antitonicity propagates the former to $-(t+2)$,
and $t+2$ satisfies the strict upper condition. These two endpoint tests
recover the boundedness used for rounding. The
[full conversion](LevelAdmissibility.lean#L105-L130) uses the local
basis identity at order $j+1$ and retains the original exceptional set.

## Which choices are shared

[The simultaneous construction](IndividualSystems.lean#L72-L100) selects
the systems once for the whole set of separated levels, before choosing
$j,z,L$. The chosen family outside the prime interval has no tests to
satisfy. Inside it the collapse and the local targets must come from the
same system. [The interpretation of the level predicate](IndividualSystems.lean#L48-L69)
allows the construction to be stored in an arithmetic model and read back
for an existing size window.

[The resulting size theorem](IndividualSystems.lean#L102-L107) still needs a
concrete model with filtration and family interpretations, the local systems
and squared approximation of P.M62188, the quantitative lifts, height and
degree inputs, and the exchange law. The source comparisons check the
numerical headers, candidate fields, finite-support quantifiers and the
projected arithmetic supply. They do not construct the local geometry.
