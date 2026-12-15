# When is the cokernel of an integer matrix cyclic?

The columns of an integer matrix $A$ generate a subgroup of
$\mathbb Z^n$. Its cokernel is the quotient
$\mathbb Z^n/A\mathbb Z^n$. Compare two matrices of determinant 4:

$$
\begin{pmatrix}2&1\\0&2\end{pmatrix},\qquad
\begin{pmatrix}2&0\\0&2\end{pmatrix}.
$$

In the first quotient the columns give $2e_1=0$ and $e_1=-2e_2$. So
$e_2$ generates everything and has order 4. In the second quotient
$2e_1=2e_2=0$, so every element is killed by 2 and no element has order 4.
Both quotients have four elements. Only the first is cyclic.

The second matrix has the common factor 2 in all its entries. The source
proves that for a $2\times2$ matrix of positive determinant this is the only
obstruction: if no integer other than $\pm1$ divides every entry, the cokernel is
cyclic of order $\det A$.

## Which integers kill the cokernel?

Assume $\det A\ne0$. An integer $e$ kills $\mathbb Z^n/A\mathbb Z^n$ when
every $ev$ has the form $Am$ with $m$ an integer vector. Since
$m=eA^{-1}v$, this says that $eA^{-1}$ has integer entries. Now
$A^{-1}=\operatorname{adj}(A)/\det A$, so the condition is

$$
\det A\ \mid\ e\,\operatorname{adj}(A)_{ij}\quad\text{for all }i,j.
$$

This is [the main lemma](Proof.lean#L39). Suppose the entries of the
adjugate have no common factor. Then some integer combination of them is
1, and the same combination of the divisibilities gives
[$\det A\mid e$](Proof.lean#L20). So every
integer that kills the cokernel is a multiple of $\det A$.

The cokernel has exactly $|\det A|$ elements. Its exponent, the
smallest positive integer that kills it, is therefore $|\det A|$ as well. A finite
abelian group whose exponent equals its order is cyclic, which [finishes the proof](Proof.lean#L79).

The [converse](Proof.lean#L89) uses the same lemma. If $d$ divides every
entry of the adjugate, then $d$ divides $\det A$, because
$A\operatorname{adj}(A)=(\det A)I$. The lemma shows that $\det A/d$ kills the
cokernel. In a cyclic group of order $|\det A|$ that forces $d=\pm1$.
Together, for $n\ge1$ and $\det A\ne0$,

$$
\mathbb Z^n/A\mathbb Z^n\text{ is cyclic}\iff
\text{the entries of }\operatorname{adj}(A)\text{ have no common factor.}
$$

## Why the source can look at the matrix itself

For two rows,

$$
\operatorname{adj}\begin{pmatrix}a&b\\c&d\end{pmatrix}
=\begin{pmatrix}d&-b\\-c&a\end{pmatrix}.
$$

The entries are the same up to sign and order, so
[one is primitive exactly when the other is](Proof.lean#L120).

This fails for three rows. The diagonal matrix with entries $1,2,2$ has no
common factor, but its adjugate is diagonal with entries $4,2,2$. The
cokernel is $(\mathbb Z/2)^2$. It has four elements and is killed by 2.
[Lean checks all three examples](Check.lean#L23-L50).

## Where the hypotheses enter

The source assumes $\det A>0$. Only $\det A\ne0$ is needed, with $|\det A|$ as the
order. The proof does need a nonzero determinant: otherwise the cokernel is
infinite and comparing the exponent with the order says nothing. We make
no statement about that case.

The source applies the result to a homomorphism
$\varphi:\mathbb Z^2\to G$ whose kernel is exactly $A\mathbb Z^2$. The image is
then a copy of the cokernel, so [some $\varphi(g)$ has order $|\det A|$ and
generates it](Proof.lean#L128). In
[project 04](../../Edition/P/Consequences/S/StableCyclicPointFromPeriodGenerator.lean#L134)
$G$ is the group of points of an elliptic curve and the result supplies a
point generating a cyclic subgroup of order $\det A$.

## Source and replay

Adapted from project 04 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M70969 12–24](../../Edition/P/Consequences/C/CyclicCokernelOfPrimitiveMatrix.lean#L17-L29) | `w383279` | Divisibility from entries without a common factor. [The new proof](Proof.lean#L20) uses the ideal they generate. |
| [P.M70969 26–85](../../Edition/P/Consequences/C/CyclicCokernelOfPrimitiveMatrix.lean#L31-L90) | `w227312` | Cyclic cokernel for two rows, split here into [the killing lemma](Proof.lean#L39), [the order](Proof.lean#L63) and [the exponent](Proof.lean#L79). |
| [P.M70969 87–110](../../Edition/P/Consequences/C/CyclicCokernelOfPrimitiveMatrix.lean#L92-L115) | `w740083` | [Transfer to an image](Proof.lean#L128). |

The statement for $n$ rows and the converse are additions.
[Check.lean](Check.lean) derives both original theorems, at their exact types,
from the new ones. It also audits axioms and confirms that no proof uses the
original theorems.

```sh
lake env python3 scripts/check_examples.py Notes/CyclicCokernel
```
