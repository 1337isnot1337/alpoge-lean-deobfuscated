# How many minor ratios must we check?

Take a matrix over a field $K$ with a finite number $n$ of columns.
Its rows may form an infinite family. Choose $n$ of them as a reference
matrix $M$ with $\det M\ne0$, and fix a subring $O$ of $K$ containing $1$.

**Every maximal minor divided by $\det M$ belongs to $O$ if and only if
this holds for every single-row replacement of $M$.** With $r$ available
rows the single-row test takes at most $nr$ checks. For $n=5$ and $r=20$, that is at most
100 tests for 15,504 choices of five rows. Repeated rows give determinant
zero, and reordering the rows changes at most the sign.

## Reading the coordinates

Take $O=\mathbb Z$ inside $\mathbb Q$. Consider two reference rows and
two new rows

$$
M=\begin{pmatrix}1/2&0\\0&1/3\end{pmatrix},\qquad
A=\begin{pmatrix}1/2&2/3\\1/2&-1/3\end{pmatrix}.
$$

Replacing the first or second row of $M$ by the first row of $A$ gives
determinants $1/6$ and $1/3$. Dividing by $\det M=1/6$ gives $(1,2)$.
The second row of $A$ gives $(1,-1)$. These are exactly the coordinates
of the new rows in the reference basis, so

$$
A=\begin{pmatrix}1&2\\1&-1\end{pmatrix}M,\qquad
\frac{\det A}{\det M}=-3.
$$

The [general proof](Proof.lean#L39) applies Cramer's rule to the transpose.
Here $A$ is the square matrix from any ordered selection of $n$ rows.
Lean calls this matrix `A.submatrix C id` and uses `A` for the whole family.
Write $A=XM$. Each entry of $X$ is one of
the tested ratios, so $\det X$ belongs to $O$. This proves the assertion
because $\det A/\det M=\det X$. The reverse implication follows by
choosing a single replacement. Row selections may repeat indices.

## Where the archive uses this calculation

In project 01 of the [Alpöge–Anonymous–Claude archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
`P.M19191` uses rows $(D_j(u_i)/u_i)_j$ of logarithmic derivatives.
[Lines 83–89](../../Edition/P/Vojta/L/LogJacobianMinorRatioIntegrality.lean#L88-L96)
express those rows in a reference basis.
[Lines 97–106](../../Edition/P/Vojta/L/LogJacobianMinorRatioIntegrality.lean#L104-L114)
use the single-row ratios inside a valuation subring.

| Original lines | Declaration | Teaching proof |
| --- | --- | --- |
| [22–32](../../Edition/P/Vojta/L/LogJacobianMinorRatioIntegrality.lean#L27-L37) | `w261037` | [Row recovery](Proof.lean#L20) |
| [63–69](../../Edition/P/Vojta/L/LogJacobianMinorRatioIntegrality.lean#L68-L74) | `w513540` | [Determinant in a subring](Proof.lean#L30) |

[Check.lean](Check.lean) recovers both original theorem types, specializes
the new test to logarithmic derivatives, verifies the numerical example
and audits axioms and direct proof dependencies. The separate construction
of a separating valuation and the final integrality theorem lie outside
this example.

```sh
lake env python3 scripts/check_examples.py Notes/MinorCoordinates
```
