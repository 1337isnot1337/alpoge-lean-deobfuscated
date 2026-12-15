# How can counting residues give a small integer kernel vector?

Consider the integer matrix

$$
A=\begin{pmatrix}
1 & 0 & 1 & 1 & 2 & 1 \\
0 & 1 & 1 & -1 & 1 & 2
\end{pmatrix}.
$$

Can we find a nonzero vector $c$ with $Ac=0$ using only $-1,0,1$?
There are $64$ binary vectors $x$ but at most $49$ distinct values of
$Ax$ modulo $7$. Two distinct vectors have the same residues. Their
difference $c$ has the right coordinates and $Ac$ is divisible by $7$
in both rows. Each row has absolute values summing to $6$, so neither
entry of $Ac$ can reach $7$ in absolute value. Both must vanish.

Here you can see a collision by eye. The first two columns add to the
third, giving $c=(1,1,-1,0,0,0)$. The count works without spotting it.

## Choose a modulus for each row

For an integer matrix with $m$ rows and $n$ columns, let
$s_i=\sum_j |a_{ij}|$. Try inputs in $\{0,\ldots,K\}^n$.
A difference $c$ of two inputs satisfies $|c_j|\le K$, hence
$|(Ac)_i|\le K s_i$. The first modulus large enough to rule out
nonzero multiples using this bound is $K s_i+1$. Even a zero row
causes no trouble. Modulo one it has just one possible residue.

So [`exists_kernel`](Proof.lean) gives a nonzero solution whenever

$$
\prod_i (K s_i+1) < (K+1)^n.
$$

**Why strict?** Take the single row $(1,K+1)$. The two counts agree
since $K(K+2)+1=(K+1)^2$. A kernel vector satisfies
$c_1=-(K+1)c_2$, so any nonzero one has $|c_1|\ge K+1$.
[`boundary`](Check.lean) checks this obstruction for every $K$.

## Recover the archive bound

Suppose $n>0$, $2m\le n$ and $|a_{ij}|\le H$. The
[source proof](../../Edition/P/Arithmetic/S/SmallIntegerKernelVector.lean#L15-L56)
handles the case of no rows separately and otherwise uses Siegel's lemma.
It bounds the exponent $m/(n-m)$ by one and obtains $n(H+1)$
as a coordinate bound. For the matrix above this gives $18$.

The counting argument gives a uniform choice $K=\max(1,nH-1)$.
Since $s_i\le nH\le K+1$, each row uses at most
$K(K+1)+1<(K+1)^2$ residues. If $m>0$, multiplying yields fewer
than $(K+1)^{2m}\le (K+1)^n$ possible outputs. If $m=0$, the empty
product is one and the input box has at least two points.

The [theta relation construction](../../Edition/P/AbelianHeights/S/SiegelRelationsForThetaModules.lean#L136-L151)
checks the same dimension inequality and uses the kernel coordinates
as coefficients of a polynomial.

## Source and checks

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01, `P.M69166` lines 10–51, `w439130.w056416.w959073`.
[Proof.lean](Proof.lean) uses only Mathlib. [Check.lean](Check.lean)
recovers the exact type of `exists_small_int_kernel_vector`, checks the
six-column example and the equality case, and audits axioms and direct
proof dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/SmallKernel
```
