# How can samples pick out a single coefficient?

Suppose we can evaluate a rational polynomial $p$ of degree less than three
at $0,1,2$. Its quadratic coefficient is

$$
[X^2]p = \tfrac12 p(0) - p(1) + \tfrac12 p(2).
$$

Try these weights on $1,X,X^2$. The three answers are $0,0,1$. The degree
bound matters. On $X^3$ the same formula gives $3$, even though its
quadratic coefficient is zero.

## Where the weights come from

Use $N$ nodes $0,\ldots,N-1$. Write $L_j$ for the Lagrange polynomial
that is one at $j$ and zero at every other node. For $\deg p < N$,
interpolation gives $p(X)=\sum_j p(j)L_j(X)$. Taking coefficients gives

$$
[X^k]p=\sum_{j=0}^{N-1} ([X^k]L_j)\,p(j).
$$

The weights depend only on $N$ and $k$. In particular, for any $m<N$,
using them on $j^m$ gives one if $m=k$ and zero otherwise. There is no
restriction on $k$. When $k\ge N$ every weight is zero.

The new application `select_degree` in [Proof.lean](Proof.lean) uses this
test on $F(t)=\sum_i t^{d_i}v_i$ with $d_i<N$ and vectors over $\mathbb Q$.
Interchanging the two finite sums leaves exactly $\sum_{i:d_i=k}v_i$.
For instance, the three weights above recover $u+v$ from
$F(t)=w+t^2u+t^2v$. Repeated exponents pose no problem.

In the [tensor power argument](../../Edition/P/Auxiliary/T/TensorDegenerationByInterpolation.lean#L51-L69)
each of $n$ factors has degree at most $D$ and vanishes in degrees below $e$.
The coefficient at $en$ is the product of the coefficients at $e$.
Applying the scalar formula to that product polynomial takes just $Dn+1$
samples, with the same weights for every tensor coordinate.

## Why the sampling cost disappears

In the [valuation comparison](../../Edition/P/Auxiliary/T/TensorDegenerationAndColorConstraints.lean#L33-L47),
write $a$ and $b$ for the valuations of the two labelled tensors.
Taking the $n$th tensor power multiplies each valuation by $n$.
The bound for a sum of $Dn+1$ terms gives

$$
na\le nb+G\log(Dn+1)
$$

for every natural $n$, with $D$ a fixed natural number and $G\ge 0$.
Why does this give $a\le b$?

* A constant error $c$ cannot cover a positive gap $a-b$. Choosing
  $n>c/(a-b)$ would give $na>nb+c$.
* For any $\varepsilon>0$, put $\delta=\varepsilon/(GD+1)$. Applying
  $\log x\le x-1$ at $x=\delta(Dn+1)$ gives

$$
G\log(Dn+1)\le nGD\delta+G(\delta-1-\log\delta)
\le n\varepsilon+G(\delta-1-\log\delta).
$$

The last term is constant in $n$, so the first step gives
$a\le b+\varepsilon$. This holds for every positive $\varepsilon$.

## Source and comparison

Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
`P.M44361`, namespace `w357961.w266676`. The inventory records one version
in projects 01 through 13 and another in `project-zeros` and
`project-zilber-pink`. Both use the same original names. Each line range
refers to the original file and links to the corresponding reading edition.

| Project 11 | Project zeros | Original | Teaching name |
| --- | --- | --- | --- |
| [11](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L16) | [11](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L17) | `v272779` | `node` |
| [13–14](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L18-L19) | [13–14](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L19-L20) | `w224038` | `node_injective` |
| [16](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L21) | [16](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L22) | `w891608` | `basisPoly` |
| [18–22](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L23-L27) | [18–22](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L24-L28) | `w695692` | `eval_basisPoly` |
| [24–26](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L29-L31) | [24–26](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L30-L32) | `w424178` | `natDegree_basisPoly_le` |
| [28–35](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L33-L40) | [27–34](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L33-L40) | `w828886` | `coeff_from_samples` |
| [37–40](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L42-L45) | [36–39](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L42-L45) | `w341239` | `select_power` |
| [42–47](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L47-L52) | [41–45](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L47-L51) | `w043944` | `le_of_constant_error` |
| [49–63](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L54-L68) | [47–59](../../Edition/P/Auxiliary/L/LagrangeBasisAtIntegerNodes.lean#L53-L65) | `w953935` | `le_of_log_error` |

The adapted proof of `coeff_from_samples` applies the coefficient map to both
sides of the interpolation identity with `congrArg`. The original rewrites
the left side of the goal. In the last two proofs we expand $n(a-b)$
explicitly and retain the $-1$ from the logarithm bound in the constant.

[Check.lean](Check.lean) compares the two definitions and seven theorem
types with each version by definitional equality. It audits the axioms of
all three sets of declarations and the extra theorem `select_degree`.
The tensor valuation argument above illustrates the use of these lemmas
and is outside the comparison.

After [setting up Lean](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/LagrangeCoefficients
```
