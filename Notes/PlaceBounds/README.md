# Why does 12 bound 41/6 at every place while 13 fails?

At the usual absolute value, $41/6$ is just below $7$. At the primes
$2$ and $3$ the denominator gives absolute values $2$ and $3$.
The [bound used in the project](../../Edition/P/Arithmetic/S/SmoothProperVarietiesAndHeights.lean#L19-L32)
takes the larger of the local norm of a positive integer $N$ and its
reciprocal. Here is what that allows at the three places that matter.

| $N$ | At infinity | At $2$ | At $3$ | Where does it fail? |
| ---: | ---: | ---: | ---: | --- |
| 6 | 6 | 2 | 3 | Infinity |
| 12 | 12 | 4 | 3 | Nowhere |
| 13 | 13 | 1 | 1 | Both primes |

At every other prime the absolute value of $41/6$ is at most one.
In fact, [Check.lean](Check.lean) proves that the integers that work
are exactly the multiples of six at least seven. More generally, for
a rational $x$, its reduced denominator must divide $N$ and $|x|$ must
be at most $N$. These two conditions suffice.

## What changes over a number field?

At a real or complex place $v$, the norm used in the project is
$v(x)^m$ with $m=1$ or $2$, respectively. The bound is $N^m$, so
taking the same power on both sides leaves just $v(x)\le N$ to check.

At a finite place $v$, we have $0<v(N)\le1$. The inequality becomes

$$v(x)\le v(N)^{-1} \quad\Longleftrightarrow\quad v(Nx)\le 1.$$

Requiring this at every finite place says precisely that $Nx$ is an
algebraic integer. This explains why passing to a **multiple** preserves
the bound. The extra integer factor preserves integrality, and the
upper bound at infinity can only grow.

## One integer for a whole family

The [source proof](../../Edition/P/Arithmetic/C/CommonPlaceBoundForFiniteFamilies.lean#L20-L78)
first chooses a suitable integer for each element, then multiplies
them together. [Proof.lean](Proof.lean) separates the two jobs.
For each $x_i$ choose a positive integer $d_i$ making $d_i x_i$
integral. Take their least common multiple $D$. Choose a natural
number $m$ above or equal to every $v(x_i)$ at infinity. There are
only finitely many such values. Now take

$$N=D\left(\left\lfloor m/D\right\rfloor+1\right).$$

This is the first multiple of $D$ strictly above $m$. Every $d_i$
divides it. The construction also works for an empty family, with $D=1$.
It need not return the smallest possible bound.

## Source and checks

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01. Line numbers below refer to the restored sources.

| Source | Step in this example |
| --- | --- |
| `P.M72878` lines 13–26 | `IndexSet.norm` and `IndexSet.bound` |
| `P.M32194` lines 11–29 | `infinite_iff` and `finite_eq` select the two sides of the maximum |
| [`P.M98110` lines 28–40](../../Edition/P/Arithmetic/A/AdmissibleIndexBoundOnPlaceInsertion.lean#L33-L45) | `integral_iff` combines the two directions |
| `P.M55956` lines 15–65 | `denominator`, `exists_bound` and the equivalence `bound_iff` |
| `P.M55956` lines 67–73, `w456585` | `source` recovers the exact type of `exists_common_place_bound` |

The family construction uses only Mathlib. The check imports the reading
edition, audits axioms and direct proof dependencies, and proves the
rational criterion and the example using the project's own definitions.

```sh
lake env python3 scripts/check_examples.py Notes/PlaceBounds
```
