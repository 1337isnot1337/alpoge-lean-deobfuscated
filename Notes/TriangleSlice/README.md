# How does a triangle of edge tests produce a diagonal?

Suppose each vertex of a triangle holds a row of three numbers from 0
to $m$. Edge 0 checks the first column at vertices 0 and 1. Edge 1
checks the second at 1 and 2. Edge 2 checks the third at 2 and 0.
The triangle tensor is 1 if all three tests pass and 0 otherwise.

For $m=2$, consider the rows

$$
\begin{pmatrix}
0 & 1 & 1 \\
0 & 0 & 2 \\
1 & 0 & 1
\end{pmatrix}.
$$

All three tests pass. Each row sums to 2, but the diagonal sums to 1.
[Lean checks](Check.lean#L12-L25) that this entry has weight 9 and
disappears when we keep only entries of weight 8.

## Why the minimum forces agreement

Write $a,b,c$ for the diagonal entries. On the support of the triangle
tensor, the local weights add up to

$$
(m-a)^2+2ac+(m-b)^2+2ba+(m-c)^2+2cb
= 2m^2+(a+b+c-m)^2.
$$

Thus the [minimum weight slice](Proof.lean#L9) imposes $a+b+c=m$.
Now choose a distinct row of sum $m$ for each symbol. Every row already
agrees with the diagonal in two places by the edge tests. Its third
entry is forced by the sum. So [all rows agree](Proof.lean#L14), and
injectivity gives the same symbol at every vertex. Conversely three
copies of one row pass every test and have minimum weight.

For $m=2k$ the source uses the rows $(i,j,2k-i-j)$ with $0\le i,j\le k$.
The [general restriction](Proof.lean#L28) also allows every nonnegative
triple of sum $m$. Choose $s$ from 0 to $m$, then $j$ from 0 to $s$,
and use $(s-j,j,m-s)$. The [number of symbols](Proof.lean#L89-L112) is

$$
1+2+\cdots+(m+1)=\frac{(m+1)(m+2)}2.
$$

For $m=2$ the square has four symbols. The full triangle adds $(2,0,0)$
and $(0,2,0)$, giving six with the same three choices on each edge.

## From a diagonal to half the perimeter

Fix a tensor valuation $F$ and three points $y$. Let $g(y)$ be their
group height and $P$ the sum of the three pairwise distances. A diagonal
on $N$ symbols has valuation $g(y)\log N$. The triangle has valuation
$P\log(m+1)$ by the edge formula. Taking the minimum slice and then
restricting cannot increase valuation, so [both alphabets give](Proof.lean#L61)

$$
g(y)\log N\le P\log(m+1).
$$

The [larger alphabet](Proof.lean#L114) improves the finite estimate.
The [square already suffices](Proof.lean#L121) to prove $2g(y)\le P$.
Take $k+1=2^t$. Then $N=(k+1)^2$ and $2k+1\le 2^{t+1}$. Canceling
$\log 2$ gives $2t g(y)\le tP+P$ for every natural $t$. Any positive
gap $2g(y)-P$ would eventually make the left side too large.

## Source and replay

Adapted from project 11 of Alpöge, Anonymous and Claude. The original
line numbers link to the reading edition.

| Passage | Coded names | Role |
| --- | --- | --- |
| [P.M29854 15–61](../../Edition/P/Auxiliary/T/TriangleTensorMinimumWeightSlice.lean#L20-L66) | `w410880`, `w176003`, `w675513`, `w787173` | Imported slice bound, edge tests and weight identities. |
| [P.M29854 63–98](../../Edition/P/Auxiliary/T/TriangleTensorMinimumWeightSlice.lean#L68-L104) | `w072370`, `w178224` | Recover the square restriction from the fixed-sum argument. |
| [P.M29854 100–115](../../Edition/P/Auxiliary/T/TriangleTensorMinimumWeightSlice.lean#L106-L121) | `w458088` | Separate the diagonal size from the edge size. |
| [P.M00624 69–83](../../Edition/P/Auxiliary/S/SubmodularityOfGroupHeights.lean#L76-L90) | `w682330` | Recover the half-perimeter bound. |

[Check.lean](Check.lean) compares all three source theorem types by
definitional equality, tests the example and audits axioms and direct
proof dependencies. The full alphabet and its bound are extensions.

```sh
lake env python3 scripts/check_examples.py Notes/TriangleSlice
```
