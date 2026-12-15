# How can a matrix send three projective points to three prescribed targets?

The first two targets determine the **directions** of the columns.
We can still rescale those columns independently. The third target tells us
how to choose their relative scale.

## Choose the columns

Over a field $K$, write a point of the projective line as a nonzero column
up to multiplication by a nonzero scalar. Use $(t,1)^T$ for a finite point
$t$ and $(1,0)^T$ for $\infty$. In particular the representatives of
$\infty,0,1$ are $e_1,e_2,e_1+e_2$.

Let $x,y,z$ represent three distinct targets and put
$[x,y]=x_0y_1-x_1y_0$. The bracket vanishes exactly when the columns
represent the same point. Take the matrix with columns $[z,y]x$ and
$[x,z]y$. Its determinant is $[z,y][x,z][x,y]$, so **each** of the three
distinctness hypotheses supplies one nonzero factor.

The image of $e_1+e_2$ is the sum of the columns. The key identity is

$$
[z,y]x+[x,z]y=[x,y]z.
$$

This is Cramer's rule with the denominator cleared. The right side is a
nonzero multiple of $z$, which is all we need. The [teaching proof](Proof.lean)
separates the identity as `scaled_sum` and uses linearity in `from_standard`.
The original expands the last matrix product in coordinates. In the
[alternate proof](../../Edition/P/PrimeCoordinates/P/ProjectiveLineTripleTransitivity.lean#L72-L90)
both columns are divided by $[x,y]$, so their sum is exactly $z$.
The two matrices give the same projective action.

For example, to send $(\infty,0,1)$ to $(0,1,\infty)$, take the columns
$(0,1)^T$ and $(-1,-1)^T$. They add to $(-1,0)^T$, representing infinity.
No special case for an infinite target appears in the matrix calculation.

## Move an arbitrary triple

Construct $A$ sending the standard triple to the source and $B$ sending it
to the target. Then $BA^{-1}$ works. The result asserts existence in
$\mathrm{GL}_2(K)$. Multiplying the whole matrix by a nonzero scalar
preserves all three images.

In [the lift to finite sequences](../../Edition/P/PrimeCoordinates/F/FinitaryLinearActionsAndDuality.lean#L212-L240)
(project 11, `P.M74226`, line 208), the field is $\mathbb F_p$. The proof
extends this action on the first two coordinates by the identity on the
others. The bracket formula $[Ax,Ay]=\det(A)[x,y]$ accounts for the extra
inverse determinant in the action on linear forms.

## Source and checks

Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 11, `P.M55535`, namespace `w357961.w080701.w251255`.
The numbers refer to the original source and link to the reading edition.

| Lines | Original | Teaching name |
| --- | --- | --- |
| [14–19](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L20-L25) | `rep`, `w126424`, `w992459` | `rep`, `rep_infty`, `rep_coe` |
| [21–24](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L27-L30) | `v633096`, `w242478` | `bracket`, `bracket_eq_zero_iff` |
| [26–33](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L32-L39) | `w054587`, `w176985` | `bracket_smul`, `bracket_mulVec` |
| [37–48](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L43-L54) | `w722335` | `image_rep` |
| [50–57](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L56-L63) | `w052869` | `image_of_rep` |
| [59–81](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L65-L87) | `w590701` | `from_standard` with `scaled_sum` |
| [83–88](../../Edition/P/PrimeCoordinates/T/TripleTransitivityOnProjectiveLine.lean#L89-L94) | `w528816` | `map_triple` |

[Check.lean](Check.lean) compares both definitions and all nine theorem
types by definitional equality. It also compares the last two theorem
types with `project-zeros`, `P.M55535`, lines 66–91, and audits the axioms
of the compared declarations and `scaled_sum`. The later lift is outside
this check.

```sh
lake env python3 scripts/check_examples.py Notes/ProjectiveTriples
```
