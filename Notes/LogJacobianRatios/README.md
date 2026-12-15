# Why does a ratio of log Jacobians survive a change of derivations?

Take $x,y$ algebraically independent over $\mathbb Q$ and use the Euler
derivations $D_1=x\partial_x$, $D_2=y\partial_y$. The logarithmic derivative
of $x^a y^b$ under these operators is the row $(a,b)$. For example,
$D_1(y/x)/(y/x)=-1$. The log matrices of $u=(xy,y/x)$ and $v=(x,y)$
are therefore

$$
A=\begin{pmatrix}1&1\\-1&1\end{pmatrix},\qquad I.
$$

Replace the operators by $2D_1+D_2$ and $D_1+3D_2$. This multiplies both
matrices on the right by $B=\begin{pmatrix}2&1\\1&3\end{pmatrix}$.
The determinants change from $2,1$ to $10,5$. Their ratio is still $2$.

## What can we cancel?

Write $J_D(u)=\det(D_j(u_i)/u_i)$. For ordinary logarithmic derivatives
take each $u_i\ne0$. Lean sets $x/0=0$, so a zero entry gives a zero row
and the determinant identities still hold.

For an embedding $\iota:K\to L$ and
operators $E_k$ on $L$, suppose that

$$
E_k(\iota x)=\sum_j M_{kj}\,\iota(D_j x).
$$

[The scale and ratio identities](Proof.lean) need this equality only at the entries of $u$ and
$v$, with the same matrix $M$ for both. Even arbitrary functions suffice.
If $e$ identifies the new indices with the old ones, reindex both rows and
columns of the old matrix by $e$. The two permutation signs cancel.
The new column $k$ has coefficients $B_{ik}=M_{k,e(i)}$. Thus

$$
J_E(\iota\circ u\circ e)=\det(B)\,\iota(J_D(u)).
$$

* [Cross multiplication](Proof.lean#L63) eliminates the common factor
  without dividing. The identity still holds if $B$ is singular.
* [Taking a ratio](Proof.lean#L70) is valid if the new reference determinant
  at $v$ is nonzero. That rules out a zero coordinate of $v$ and forces
  both $\det(B)$ and $J_D(v)$ to be nonzero. It imposes no such condition
  on $u$. Repeating $D_1$ twice makes both new determinants zero.
  In Lean, $0/0=0$, so the ratio would change from $2$ to $0$.
* [Independent evaluations](Proof.lean#L47) on a separate finite list $t$
  certify $\det(B)\ne0$ if the same identity with the same $M$ holds on
  $t$ and the evaluation vectors are linearly independent over $L$. A relation among the columns of $B$ would give the same
  relation among the vectors $(E_k(\iota(t_i)))_i$. One still needs a
  nonzero old reference determinant to divide.

## Source and replay

Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01. Original line numbers link to the reading edition.

| Source | Original | Teaching proof |
| --- | --- | --- |
| [P.M77983 15–16](../../Edition/P/Vojta/L/LogJacobianSpecializationFramework.lean#L20-L21) | `w965591` | `logDet` |
| [P.M09180 123–136](../../Edition/P/Vojta/L/LogJacobianChangeOfDerivations.lean#L128-L141) | `w019389` | `scale` |
| [P.M09180 138–151](../../Edition/P/Vojta/L/LogJacobianChangeOfDerivations.lean#L143-L156) | `w020091` | `scale_ne_zero` |

[Check.lean](Check.lean) specializes the definition and both theorems to
the original characteristic-zero derivations. It checks the rational matrix
calculations in both examples, audits axioms and checks direct proof
dependencies. The Euler derivations supply the motivation for the matrices.
The [later contraction proof](../../Edition/P/Vojta/L/LogJacobianChangeOfDerivations.lean#L261-L272)
constructs the operator formulas and independent evaluations. This example
starts with those inputs.

```sh
lake env python3 scripts/check_examples.py Notes/LogJacobianRatios
```
