# Why does anticommuting with an invertible matrix force trace zero?

Conjugating a matrix preserves its trace. If $M$ anticommutes with $B$,
conjugating $M$ by $B$ also changes its sign. So the trace must equal
its own negative.

Let $n$ be a finite index type with decidable equality and $F$ a field
with $2 \ne 0$. Suppose $B,M \in M_n(F)$ are square matrices with
$\det B \ne 0$ and $MB=-BM$. Then $\operatorname{tr}(M)=0$.

## Compute the same trace two ways

The [teaching proof](Proof.lean) starts with $\operatorname{tr}(MBB^{-1})$.
Since $\det B \ne 0$, the matrix $B$ has an inverse. In `trace_mul_mul_inv`
we cancel the last two factors to get

$$
\operatorname{tr}(MBB^{-1})=\operatorname{tr}(M).
$$

If we swap $M$ and $B$ first, we pick up a minus sign and $M$ now
separates $B$ from $B^{-1}$. In `trace_conj` we use cyclic
invariance of the trace (`Matrix.trace_mul_comm`) to move the leading
$B$ to the end, where it cancels with $B^{-1}$.

$$
\operatorname{tr}(BMB^{-1})
=\operatorname{tr}(MB^{-1}B)
=\operatorname{tr}(M).
$$

Now `two_mul_trace_eq_zero` substitutes $MB=-BM$ into the first
calculation and uses the second to get

$$
-\operatorname{tr}(M)=-\operatorname{tr}(BMB^{-1})
=\operatorname{tr}(MBB^{-1})=\operatorname{tr}(M).
$$

Adding $\operatorname{tr}(M)$ to both sides gives
$2\operatorname{tr}(M)=0$. This step works even in characteristic two.
Only `trace_eq_zero_of_anticommute` needs $2 \ne 0$ to cancel the
factor of two and conclude $\operatorname{tr}(M)=0$.

## Try a row swap

Over $\mathbb{Q}$, take

$$
M=\begin{pmatrix}1&2\\-2&-1\end{pmatrix},
\qquad B=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

Here $\det B=-1 \ne 0$ and $B^{-1}=B$. Multiplying on the right
swaps the columns of $M$. Multiplying on the left swaps its rows.

$$
MB=\begin{pmatrix}2&1\\-1&-2\end{pmatrix},
\qquad BM=\begin{pmatrix}-2&-1\\1&2\end{pmatrix}.
$$

Thus $MB=-BM$. Swapping the columns of $BM$ gives
$BMB^{-1}=\begin{pmatrix}-1&-2\\2&1\end{pmatrix}=-M$.
The diagonal entries of $M$ cancel, so $\operatorname{tr}(M)=1+(-1)=0$.

To see why $2 \ne 0$ matters, take $B=M=I$ of size one over
$\mathbb{F}_2$. Then $I=-I$, so $MB=-BM$ even though
$\operatorname{tr}(I)=1 \ne 0$. Both examples are calculations by hand.

## Source and checks

Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 04, `P.M35388`, lines 8–22, `Matrix.w853103`
(`Matrix.trace_eq_zero_of_anticommute` in the reading edition).
The numbers refer to the original source and link to the reading edition.

| Lines | Original | Teaching name |
| --- | --- | --- |
| [8–22](../../Edition/P/AdditionalResults/A/AnticommutingMatrixTraceZero.lean#L13-L27) | `Matrix.w853103` | `trace_eq_zero_of_anticommute` |
| [11–13](../../Edition/P/AdditionalResults/A/AnticommutingMatrixTraceZero.lean#L16-L18) | `hu`, `h1` | `trace_mul_mul_inv` |
| [14–16](../../Edition/P/AdditionalResults/A/AnticommutingMatrixTraceZero.lean#L19-L21) | `h3` | `trace_conj` |
| [17–21](../../Edition/P/AdditionalResults/A/AnticommutingMatrixTraceZero.lean#L22-L26) | rewrite of `h1`, `h4` | `two_mul_trace_eq_zero` |

[Check.lean](Check.lean) uses `rfl` to check that the teaching and reading
editions of the final theorem have definitionally equal types for arbitrary
universe levels `u` and `v`. It audits the axioms of all five declarations
(the three teaching lemmas and both versions of the final theorem), allowing
only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env python3 scripts/check_examples.py Notes/AnticommutingTrace
```
