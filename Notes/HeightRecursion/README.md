# Where does the 9 in the height bound come from?

For a number field $F$ write $d=[F:\mathbb Q]$ and
$L=\log|\operatorname{disc} F|$. Given a natural number $B$, the
[error term in the height inequality](../../Edition/P/NumberFields/U/UniformHeightAndBinaryFormRadicals.lean#L12-L23) is

$$P_B(F)=B\left((1+\log d)^B+\frac{L}{d}\right).$$

The [source proof](../../Edition/P/NumberFields/H/HeightRecursionDiscriminantEstimate.lean#L11-L52)
bounds the power by $B! e d$ using one term of the exponential series.
Since the power is at least one, it can absorb the second summand by
multiplying by $1+L/d$. This gives $B B! e(d+L)$. The bounds $e<3$
and $d+L\le 3(1+L)$ explain the coefficient $9$.

We will instead get $P_B(F)\le B B!(1+2L)$. For example, at $B=2$
the coefficient of $1+L$ can drop from $36$ to $8$.

## Keep the shift in the exponential

For $B\ge1$ and $x\ge0$, apply $1+t\le e^t$ with $t=x/B-1$ and
raise to the power $B$. This gives $x^B\le B^B e^{x-B}$.

Why does the exponent shift help? Take $x=B+1$. Dividing by $B!$
shows that passing from $B$ to $B+1$ costs at most a factor of $e$.

$$\frac{(B+1)^{B+1}}{(B+1)!}=\frac{(B+1)^B}{B!}
\le e\frac{B^B}{B!}.$$

The ratio starts at 1 for $B=1$, so $B^B/B!\le e^{B-1}$.
Now take $x=1+\log d$. The two shifts cancel.

$$\frac{(1+\log d)^B}{B!}\le e^{B-1} e^{1+\log d-B}=d.$$

For $B=0$ this just says $1\le d$. See [Proof.lean](Proof.lean).

## Keep the discriminant term additive

For $d\ge2$ the [discriminant estimate](../../Edition/P/NumberFields/N/NumberFieldDegreeDiscriminantBound.lean#L11-L21)
gives $|\operatorname{disc} F|\ge (4/9)(3\pi/4)^d$. Each factor
$3\pi/4$ exceeds $9/4$. One cancels the prefactor, so
$|\operatorname{disc} F|\ge 2^{d-1}$. Thus $L\ge (d-1)\log 2$.

Since $\log 2>2/3$, we have $d-1\le 3L/2$. Also $L/d\le L/2$.
Adding gives $d+L/d\le1+2L$. For $d=1$ the same conclusion follows
from $L\ge0$. See [Degree.lean](Degree.lean).

Using $B!\ge1$ for the second summand gives

$$P_B(F)\le B B!\left(d+\frac Ld\right)
\le B B!(1+2L)\le 2B B!(1+L).$$

## Source and checks

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 06. The two proof files use only Mathlib. [Check.lean](Check.lean)
recovers the first two statements at their exact source types and audits
axioms and direct proof dependencies.

| Restored source | Reading edition | Here |
| --- | --- | --- |
| `P.M77537`, `w989390`, lines 6–43 | `degree_le_twice_one_add_log_discr` | `source_degree` via `degree_sum` |
| `P.M52806`, `w460597`, lines 13–47 | `height_recursion_discriminant_bound` | `source_height` via `parameter` |
| `P.M57941`, `w696168`, lines 48–53 | [`conductor_family_of_height_radical`](../../Edition/P/NumberFields/U/UniformHeightAndBinaryFormRadicals.lean#L54-L59) | `conductor` uses $2B B!$ |

The last step still assumes the family of height–radical inequalities.
It changes the error term in that implication and leaves the published
statements untouched.

```sh
lake env python3 scripts/check_examples.py Notes/HeightRecursion
```
