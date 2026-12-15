# Why must a matrix commuting with a non-scalar 2×2 matrix A have the form aI + bA?

Adding $aI$ changes both diagonal entries by the same amount. It leaves
the **off-diagonal entries** and the **difference of the diagonal entries**
unchanged. Any one of these three quantities that is nonzero for $A$ lets
us read off $b$.

## Read the equation one entry at a time

Let $A,M$ be $2\times 2$ matrices over a field $F$. Suppose $A\ne sI$
for every $s\in F$ and $MA=AM$. We want $a,b\in F$ such that $M=aI+bA$.
Once we have $b$, the top left entry gives $a=M_{00}-bA_{00}$.

How do we know the other entries agree? For $i,j\in\{0,1\}$,
`commute_entry` in the [teaching proof](Proof.lean) expands the $(i,j)$
entry of $MA=AM$ to give

$$
M_{i0}A_{0j}+M_{i1}A_{1j}=A_{i0}M_{0j}+A_{i1}M_{1j}.
$$

## Find a nonzero denominator

**If $A_{01}\ne 0$**, take $b=M_{01}/A_{01}$. The $(0,0)$ equation
reduces to $M_{01}A_{10}=A_{01}M_{10}$, so $M_{10}=bA_{10}$.
The $(0,1)$ equation gives

$$
A_{01}(M_{00}-M_{11})=M_{01}(A_{00}-A_{11}).
$$

Dividing by $A_{01}$ gives $M_{11}=M_{00}-bA_{00}+bA_{11}=a+bA_{11}$.
This finishes `eq_add_smul_of_upper_ne_zero`.

**If $A_{01}=0$ and $A_{10}\ne 0$**, the $(1,1)$ equation gives
$M_{01}A_{10}=0$, so $M_{01}=0$. Now take $b=M_{10}/A_{10}$.
In `eq_add_smul_of_lower_ne_zero` the $(1,0)$ equation gives

$$
A_{10}(M_{00}-M_{11})=M_{10}(A_{00}-A_{11}),
$$

so again $M_{11}=a+bA_{11}$.

**If $A_{01}=A_{10}=0$**, we need the non-scalar hypothesis.
If $A_{00}-A_{11}$ were zero, we would have $A=A_{00}I$.
The $(0,1)$ and $(1,0)$ equations now give

$$
M_{01}(A_{00}-A_{11})=M_{10}(A_{00}-A_{11})=0.
$$

Thus $M_{01}=M_{10}=0$. In `eq_add_smul_of_diagonal` we subtract the
two desired diagonal equations to eliminate $a$. This gives

$$
b=\frac{M_{00}-M_{11}}{A_{00}-A_{11}},\qquad a=M_{00}-bA_{00}.
$$

Then $a+bA_{11}=M_{00}-b(A_{00}-A_{11})=M_{11}$.

## Try it over the rationals

Take

$$
A=\begin{pmatrix}1&2\\3&4\end{pmatrix},\qquad
M=\begin{pmatrix}5&4\\6&11\end{pmatrix}.
$$

Multiplying in both orders gives

$$
\begin{aligned}
MA&=\begin{pmatrix}5+12&10+16\\6+33&12+44\end{pmatrix}
=\begin{pmatrix}17&26\\39&56\end{pmatrix},\\
AM&=\begin{pmatrix}5+12&4+22\\15+24&12+44\end{pmatrix}
=\begin{pmatrix}17&26\\39&56\end{pmatrix}.
\end{aligned}
$$

The top right entry of $A$ is $2$, so the first case gives $b=4/2=2$
and $a=5-2\cdot 1=3$. Indeed,

$$
3I+2A=\begin{pmatrix}3+2&4\\6&3+8\end{pmatrix}=M.
$$

## Source and checks

Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 04, `P.M13680`, lines 13–56. The reading edition renames
`Matrix.w807242` to `Matrix.eq_add_smul_of_commute_not_scalar`.
The numbers refer to the original source and link to the reading edition.

| Lines | Original | Teaching name |
| --- | --- | --- |
| [13–56](../../Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L18-L61) | `Matrix.w807242` | `eq_add_smul_of_commute_not_scalar` |
| [16–21](../../Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L21-L26) | `e`, `w783849`, `w254759`, `w754179`, `w206190` | `commute_entry` |
| [22–40](../../Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L27-L45) | Case splits and diagonal case (`w437290`, `hy`, `hz`) | `eq_add_smul_of_diagonal` |
| [41–48](../../Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L46-L53) | Nonzero lower entry | `eq_add_smul_of_lower_ne_zero` |
| [49–56](../../Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L54-L61) | Nonzero upper entry | `eq_add_smul_of_upper_ne_zero` |

The teaching proof splits the single theorem into an entry calculation
and three case lemmas. In the lower case it uses `h01 : A 0 1 = 0`
to prove $M_{01}=0$ explicitly. The original checks that entry directly
with the $(1,1)$ equation.

[Check.lean](Check.lean) uses `rfl` to check that the types of
`Centralizer2x2.eq_add_smul_of_commute_not_scalar` and
`Matrix.eq_add_smul_of_commute_not_scalar` are definitionally equal.
It audits the axioms of all five declarations in [Proof.lean](Proof.lean)
and the reading edition theorem, allowing only `propext`, `Classical.choice`
and `Quot.sound`.

```sh
lake env python3 scripts/check_examples.py Notes/Centralizer2x2
```
