# Why does a polynomial degeneration give a valuation inequality?

Suppose a polynomial of degree at most two encodes a tensor entry in its
linear coefficient. Ordinary interpolation uses three evaluations.
For ten copies one could expand the product of ten interpolation formulas,
giving $3^{10}$ terms. Instead, multiply the ten polynomials **in one variable**.
If their constant terms vanish, the coefficient of degree ten is the desired
product. The degree is at most twenty, so **21 evaluations suffice**.

[The Lean proof](Proof.lean) uses exactly this saving to show that if $T$
degenerates to $S$, then $F(S)\le F(T)$ for any tensor valuation $F$ in
the [source framework](../../Edition/P/Auxiliary/A/AsymptoticTensorRestrictionValuations.lean#L114-L137)
and any fixed labeling of the vertices.

## Multiply first, then interpolate

A tensor $T$ assigns a rational number to each choice of one index $z_v$
at each vertex $v$ of a finite set $V$. Take a matrix $A_v(t)$ over
$\mathbb Q[t]$ at every vertex. The transformed entry at $x$ is

$$
P_x(t)=\sum_z T(z)\prod_{v\in V} A_v(t)_{x_v,z_v}.
$$

The [degeneration hypothesis](../../Edition/P/Auxiliary/A/AsymptoticTensorRestrictionValuations.lean#L90-L92)
says that all coefficients below $e$ vanish and $[t^e]P_x=S(x)$.
This allows $S(x)=0$. For $n$ input tuples $x_i$, factor $t^e$ out of
every polynomial and take the constant coefficient of the product left over.
Thus

$$
[t^{en}]\prod_{i=1}^n P_{x_i}(t)
= \prod_{i=1}^n S(x_i)=S^{\otimes n}(x).
$$

Let $D$ be the sum over vertices of the largest entry degree at each vertex,
using zero for an empty matrix. A summand of $P_x$ uses one entry per
vertex, so the whole product has degree at most $Dn$. Interpolate at the
rational nodes $0,\ldots,Dn$. The weight at node $j$ is $[t^{en}]L_j(t)$,
where $L_j$ is its Lagrange basis polynomial. The weights depend on $e$,
$n$ and $D$, independently of the tensor entries.

At a single node $j$, the product of the evaluations is a local
transformation of $T^{\otimes n}$. Its matrix at $v$ has entries
$\prod_i A_v(j)_{x_{v,i},z_{v,i}}$. To incorporate the weight for $j$,
multiply **one** vertex matrix by it. This leaves every other vertex
unchanged, in particular any constant matrix there still gives its usual
tensor power. We now have a sum of $Dn+1$ rational restrictions.

## Where the extra cost goes

Write $F(S)$ for the valuation with labels $y$ fixed. Each restriction has
value at most $F(T^{\otimes n})$. For a nonzero sum the imported valuation
bound charges at most $g(y)$ times the logarithm of the number of summands
above their largest value. Here $g(y)$ is the value of the two-symbol
diagonal tensor divided by $\log 2$. If $S\ne 0$, its powers stay nonzero,
so [the finite-power estimate](Proof.lean#L109) gives

$$
nF(S)\le nF(T)+g(y)\log(Dn+1).
$$

The same $D$ works for every $n$. Dividing by positive $n$ makes the
extra cost tend to zero. Lean uses the equivalent
[linear comparison lemma](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L54).
For $S=0$, nonnegativity suffices. When $V$ is empty there is no vertex
to absorb a weight, but all labels agree vacuously and both valuations
are zero by the valuation laws.

## Source and replay

Original mathematics by Alpöge, Anonymous and Claude. The links follow
the project 11 archive. The proof retains the reading edition's tensor
definitions, product law for local maps, scalar interpolation and growth
bounds, and general valuation inequalities. It derives the displayed
finite-power estimate separately. The later color constraints in P.M86327
are outside this example.

| Original lines | Coded name | Teaching proof |
| --- | --- | --- |
| [P.M61983 14–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L14-L15) | `w888415` | [`transformedEntry`](Proof.lean#L19) |
| [P.M61983 17–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L17-L18) | `v957260` | [`degreeBudget`](Proof.lean#L24) |
| [P.M61983 20–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L20-L24) | `w704082` | [`entryDegree`](Proof.lean#L28) |
| [P.M61983 26–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L26-L29) | `w216341` | [`evaluateEntry`](Proof.lean#L39) |
| [P.M61983 31–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L31-L38) | `w177059` | [`firstProductCoeff`](Proof.lean#L45) |
| [P.M61983 40–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L40-L43) | `w476166` | [`scaleOneVertex`](Proof.lean#L58) |
| [P.M61983 45–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M61983.lean#L45-L63) | `w799113` | [`interpolatePower`](Proof.lean#L65) |
| [P.M86327 16–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L16-L24) | `w119258.w521474` | [`sumOfRestrictions`](Proof.lean#L92) |
| [P.M86327 26–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L26-L39) | `v412880.w954380` | [`valuationMonotone`](Proof.lean#L122) |

The [checker](Check.lean) compares all nine declaration types and both
definition bodies by definitional equality. It audits the axioms of the
seven source theorems and eight teaching theorems, and checks that the
final proof uses the local interpolation and valuation steps.

```sh
lake env python3 scripts/check_examples.py Notes/TensorPowers
```
