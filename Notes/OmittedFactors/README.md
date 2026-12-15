# Why these two linear multipliers are unique

Over the rationals, take the nodes 0 and 1 and square their linear factors.
Omitting one factor at a time gives a decomposition of a cubic.

$$1+X^3=(2X+1)(X-1)^2+(3-X)X^2.$$

How would you find the first multiplier? Reduce modulo $X^2$. The left
side becomes 1 and $(X-1)^2$ becomes $1-2X$, whose inverse modulo $X^2$
is $1+2X$. Subtract the first summand and divide the remainder by $X^2$.
This gives $3-X$.

## What fixes the degree?

Let $q$ be positive, $e$ a nonnegative integer, and take $q$ distinct nodes $\theta_i$ in a field.
Write $L_i=(X-\theta_i)^e$ and $F_i=\prod_{j\ne i}L_j$. Each $F_i$ has
degree $D=(q-1)e$. For a polynomial $p$ of degree at most $N$, we seek

$$p=\sum_i r_i F_i,\qquad \deg r_i\le N-D.$$

The source assumes $qe\le N$. [Proof.lean](Proof.lean) proves existence
for $qe\le N+1$ and uniqueness at equality. Here is why the extra case works.

1. **Isolate a multiplier.** Modulo $L_i$ every term except $r_i F_i$
   vanishes. Distinct nodes make $F_i$ coprime to $L_i$. Use Bézout to
   find $b_i$ with $b_i F_i\equiv 1\pmod{L_i}$.
2. **Leave one index free.** For each $i\ne v_0$, take the remainder of
   $p b_i$ modulo $L_i$. Each nonzero remainder has degree at most $e-1$,
   so its contribution has degree at most $D+e-1=qe-1\le N$.
   When $e=0$ all remainders vanish.
3. **Divide once.** Subtract these contributions from $p$. The residual
   is divisible by every $L_i$ with $i\ne v_0$, hence by their product
   $F_{v_0}$. The quotient gives the last multiplier of degree at most $N-D$.

At $qe=N+1$, every multiplier has degree less than $e$. Two choices
for the same multiplier differ by a multiple of $L_i$, so they must agree.
In the cubic example $q=e=2$ and $N=3$. Lowering $N$ to 2 would force
constant multipliers. Even $1=a(X-1)^2+bX^2$ is then impossible over
the rationals. Evaluating at 0 and 1 forces $a=b=1$, which fails at 2.

## Source and checks

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01, `P.M10406`, lines 19–90, `w439130.w000119.w379375`
([reading edition](../../Edition/P/Arithmetic/H/HomogeneousOmittedFactorDecomposition.lean#L24-L95)).
The source combines a single Bézout sum with a correction at one index.
Its [application to binary forms](../../Edition/P/Arithmetic/H/HomogeneousOmittedFactorDecomposition.lean#L179-L191)
uses the degree bound to homogenize the multipliers. This example treats
only the one-variable step.

[Check.lean](Check.lean) specializes the independent proof to the exact
source type, combines existence and uniqueness at the boundary, and checks
the cubic identity, both multiplier degrees and the obstruction for constants.
It also checks proof dependencies and axioms.

```sh
python3 scripts/edition.py --restore project-01 P.M10406
lake env python3 scripts/check_examples.py Notes/OmittedFactors
```
