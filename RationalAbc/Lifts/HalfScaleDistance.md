# Hadamard metric cones and the half-scale distance bound

Reading edition of Alpöge–Anonymous–Claude, project 11:
`P.M44698` (lines 13–15), `P.M27586` (lines 10–92), `P.M08252` (lines 17–24),
`P.M03765` (lines 27–34), `P.M70436` (lines 13–24), `P.M50574` (lines 17–100),
`P.M40305` (lines 13–24), `P.M54950` (lines 47–48), and `P.M75696` (lines 12–41).

## Why the lift family lives in a Hadamard metric cone

The lift construction in [Integration/Lifts.lean](../../Integration/Lifts.lean) performs
two coupled inductions over primes $p \in [J^{10}, 2J^{10}]$: a $(k, j)$ diagonal
approximation induction and a size induction up to $2J$. Both inductions rely on
non-positive curvature in the ambient space of valued filtrations (`W.M.F`):

1. **Hadamard / CAT(0) curvature ([MetricCone.lean](MetricCone.lean), `P.M44698`):**
   Every pair $(x, y)$ admits a midpoint $m$ satisfying the Bruhat–Tits CN inequality
   $$d(z, m)^2 \le \frac{d(z, x)^2 + d(z, y)^2}{2} - \frac{d(x, y)^2}{4}.$$
   Completeness makes the set of attainable parameters closed. For each $t \in [0,1]$,
   take the greatest attainable parameter $a \le t$ and the least $b \ge t$.
   If $a<b$, their midpoint contradicts one of the two choices. Thus $a=t=b$,
   giving the geodesic at every parameter (`P.M27586`, `P.M08252`).
2. **Metric cone structure (`P.M70436`):**
   An $\mathbb{R}_{\ge 0}$-action scales distances homogeneously ($d(ax, ay) = a\,d(x, y)$)
   and moves linearly along rays ($d(ax, bx) = |a - b|\,d(x, 0)$). Define the radial norm
   $\|x\| = d(x, 0)$ and polar pairing
   $$\langle x, y \rangle = \frac{\|x\|^2 + \|y\|^2 - d(x, y)^2}{2}.$$
   The triangle inequality alone already gives Cauchy–Schwarz $\langle x, y \rangle \le \|x\|\|y\|$
   (`P.M40305`, lines 13–24).
3. **Why polar homogeneity holds automatically (`P.M50574`):**
   Along the radial geodesic $t \mapsto t \cdot x$ from $0$ to $x$, the CN inequality at
   $t = a \in [0, 1]$ rearranges directly into $a\langle x, y \rangle \le \langle a \cdot x, y \rangle$.
   Applying the same bound to $(y, a \cdot x)$ yields
   $a\langle y, a \cdot x \rangle \le \langle a \cdot y, a \cdot x \rangle = a^2 \langle y, x \rangle$,
   so for $0<a\le 1$ we can divide by $a$ to get equality. At $a=0$ both sides vanish.
   For $a>1$ apply the result to $a^{-1}$ and $a\cdot x$ to recover
   $\langle a \cdot x, y \rangle = a\langle x, y \rangle$.

## The half-scale contraction (`P.M75696`)

Using radial homogeneity of $\langle \cdot, \cdot \rangle$, expanding $4\,d(\tfrac{1}{2}y, x)^2$
gives the exact cone parallelogram identity ([HalfScaleDistance.lean](HalfScaleDistance.lean)):

$$4\,d\!\left(\tfrac{1}{2} y, x\right)^2 = 2\|x\|^2 - \|y\|^2 + 2\,d(y, x)^2.$$

When $d(y, x) \le e$ and $c/2 + e \le \|x\|$ ($c > 0$), we have $2\|x\| - \|y\| \ge c/2$, so
completing the square absorbs the $2e^2$ defect into a purely quadratic error $e^2/c$:

$$d\!\left(\tfrac{1}{2} y, x\right) \le \|x\| - \frac{\|y\|}{2} + \frac{e^2}{c}.$$

This supplies the standalone proof of `half_scale_distance`, the first leaf input in the
size-induction layer of [Integration/Lifts.lean](../../Integration/Lifts.lean#L157-L162).
