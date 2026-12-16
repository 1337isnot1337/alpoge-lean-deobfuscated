# Why less than half the domain is exceptional

The proof of [the small shear estimate](../../Edition/P/NumberFields/S/SmallShearExceptionalSetVolume.lean#L34-L37)
needs an exceptional set to occupy less than half a fundamental domain.
Where does the strict inequality come from? The last numerical step compares
a volume factor with $36^d$. In fact the factor is at most $16^d$.

## Count one place at a time

A number field with $r$ real places and $s$ complex places has degree
$d=r+2s$. At radius one, a real interval has length 2 and a complex disk
has area $\pi$. Their product gives the mixed ball volume $c=2^r\pi^s$.
The proof uses two such volumes. A further $4^s$ comes from squaring the
covolume identity $V=2^{-s}\sqrt{|\operatorname{disc} F|}$.

| Place | Contribution to $c^2 4^s$ | Degree used |
| --- | --- | --- |
| Real | $4$ | 1 |
| Complex | $4\pi^2<4^3$ | 2 |

Since $r+s\ge1$, we can include the extra factor of four and still get

$$
4c^2 4^s \le 4^{1+r+3s} \le 4^{2r+4s} = 16^d.
$$

The rational field has $r=1$, $s=0$ and $c=2$. Its left side is exactly
16, so no smaller base works uniformly. The source uses a **strict**
bound with base 36, which follows because $d>0$.

## Apply the bound

Fix a nonzero fractional ideal and a sufficiently small positive $\varepsilon$.
Let $V>0$ be the volume of the fundamental domain and $m$ the volume of
the exceptional set inside it.
The [counting argument](../../Edition/P/NumberFields/S/SmallShearExceptionalSetVolume.lean#L135-L160)
gives $m V\,36^d\le 2c^2 |\operatorname{disc} F|$. Substituting
$|\operatorname{disc} F|=V^2 4^s$ and cancelling $V$ gives

$$
\frac{2m}{V}\le \frac{4c^2 4^s}{36^d}\le \left(\frac49\right)^d.
$$

Even in degree one this gives $m/V\le 2/9$. The sharpness example concerns
the numerical factor alone. It does not assert equality for the exceptional volume.

## Source and replay

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 01. [Proof.lean](Proof.lean) uses only Mathlib.

* `P.M27503`, lines 9–36, [`convex_body_factor_sq_lt_pow`](../../Edition/P/NumberFields/C/ConvexBodyFactorEstimate.lean#L14-L41) (`w229046`).
  The source compares powers of 40 and 32. `factor_le` counts powers of four
  instead, and `rational` checks the equality case.
* `P.M96470`, lines 117–122 and 146–155. `volume_bound` takes the covolume
  identity and the counting inequality as hypotheses. It proves just the
  numerical conclusion, leaving the geometric estimates to the source.

[Check.lean](Check.lean) derives the original strict inequality at its exact
type, checks the use of `factor_le` and audits the axioms.

```sh
lake env python3 scripts/check_examples.py Notes/ConvexBodyFactor
```
