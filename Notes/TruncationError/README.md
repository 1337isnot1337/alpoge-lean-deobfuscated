# How small can the grid truncation constants be?

In the [grid expansion](../../Edition/P/Auxiliary/G/GridExpansionToAsymptoticRestriction.lean#L56-L63)
write $N=k(\kappa h)^2$, $q=\lfloor N/100\rfloor$ and $A=q+1$.
The [next step](../../Edition/P/Auxiliary/G/GridExpansionToAsymptoticRestriction.lean#L120-L126)
needs an exponentially small error. For positive integers $u,n$ and
real $C\ge 1$, the [teaching proof](Proof.lean#L59) gives

$$
2^{-A}+3^N (2^{-du})^A (2^{8u})^{N-A}\le e^{-Cn}
\qquad\text{if } d\ge952,\quad N\ge216Cn.
$$

Here $d$ is an integer. In the notation of the grid expansion the
arguments `e` and `b` take the values $2^{-du}$ and $2^{8u}$. The source uses
$d=1100$ and $N\ge400Cn$. Both changes concern this error estimate alone.

## Why 952 works

[Bound the second term](Proof.lean#L12) by $2^{-A}$. Multiplying the
desired inequality by $2^{duA+A}$ leaves

$$
3^N 2^{8u(N-A)}2^A\le 2^{duA}.
$$

Group the $N$ ternary choices into $A$ blocks of at most 100. Since
$3^{100}\le 2^{159}$, they cost at most $159A$ binary digits.
Also $N-A\le 99A$, so the growing factor costs at most $792uA$.
The last $2^A$ costs $A$ more. As $u\ge1$, the total is at most
$(159+792+1)uA=952uA$.

## Why the last incomplete block matters

Adding the bounds for the two terms gives $2\cdot2^{-A}=2^{-q}$.
We need [the comparison](Proof.lean#L39) $Cn\le q\log 2$.
Since $N\ge216Cn\ge216$, we have $q\ge2$. Thus

$$
N\le100q+99\le\frac{299}{2}q,
\qquad
Cn\le\frac{299}{432}q\le q\log 2.
$$

The ratio $N/q$ reaches $299/2$ at $N=299$, with two full blocks and 99
positions left over. Take $n=1$ and $C=299/215$. Then $N=215Cn$,
yet $2\log 2\approx1.3863<299/215\approx1.3907$.
This [checked example](Proof.lean#L49) makes 216 the least integer
multiplier for the block comparison. The original sum may be smaller
than $2^{-q}$, so the example leaves its optimal multiplier open.

## Source and replay

Original mathematics by Alpöge, Anonymous and Claude.
Project 11 [P.M07064, lines 9–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M07064.lean#L9-L43)
calls the theorem `w357961.v816579.w410888.w739441`.
The [reading edition](../../Edition/P/Auxiliary/G/GridExpansionNumericalEstimates.lean#L14-L48)
names it `truncation_error_le_exp_neg`. The proof imports only Mathlib.
The [checker](Check.lean) compares the [specialization](Proof.lean#L75)
at the original constants by `rfl`, verifies the direct proof dependencies
and audits the axioms of all five local results and the source theorem.

```sh
lake env python3 scripts/check_examples.py Notes/TruncationError
```
