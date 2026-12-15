# Why the Reference Family Construction Succeeds

The lift construction requires a one-parameter family $q : \mathbb{Z} \to X$ in a metric cone, together with its pushed-forward image in a target cone, to satisfy the *good-reference* criteria (`P.M54950`, lines 24–25, 39–41): every point $q(\sigma)$ must carry a common radial norm $\nu$ and degree $0$, and evaluating $q$ across the $k = \lceil l \rceil$ consecutive sample indices $1, \dots, k$ must produce a point $g$ obeying both a quadratic lower bound on $\|g\|^2$ and a metric proximity bound $d(g, k \cdot q(\sigma)) \le 3l/t$.

## Constant Norm and Zero Degree via Orthogonal Level Sums

At level $j < n$ and compatible directions $(E_1, E_2)$, the reference family scales the sum of two adjacent tower levels by $\mathrm{lo}(\eta, l)$: level $j+1$ along the mixed direction $\mathrm{mix}(E_1, E_2, \sigma)$ and level $j$ along $E_2$ (`P.M54950`, lines 43–44; `P.M22820`, lines 39–40). Every admissible direction at level $i \le n$ has degree $0$ and squared radial norm $i\,\delta(\eta)$, where $\delta(\eta)$ denotes the level increment. Because the two adjacent levels combine orthogonally—so their squared norms add—the unscaled endpoint sum has squared norm
$$
(j + 1)\delta(\eta) + j\,\delta(\eta) = (2j + 1)\delta(\eta),
$$
entirely independent of $\sigma$ (`P.M22820`, lines 30–38). Radial homogeneity of the cone norm together with additivity and homogeneity of degree immediately yield $\|q(\sigma)\| = \mathrm{lo}(\eta, l)\sqrt{(2j+1)\delta(\eta)}$ and $\deg(q(\sigma)) = 0$ for all $\sigma \in \mathbb{Z}$ (`P.M22820`, lines 41–43).

## Distinct Residues and the Quadratic Lower Bound

The parameter bounds $t \ge 10^6$ and $t^{20} \le l \le p$ imply $l \ge 3$ and hence $3 \le k \le p$ for $k = \lceil l \rceil$ (`P.M54950`, lines 29–34; `P.M22820`, lines 48–56). Because $k \le p$, the consecutive integers $1, \dots, k$ inject into $\mathbb{Z}/p\mathbb{Z}$ (`P.M22820`, lines 9–12), supplying distinct residue classes for sample evaluation. Simultaneously, $k \ge 3$ and $e^{\delta(\eta)} \le 3/2$ verify the tower threshold $2 e^{\delta(\eta)} / k \le 1$ (`P.M22820`, lines 60–63), activating the external normalized tower estimates (`P.M22820`, lines 64–73).

The first tower estimate bounds the squared-norm deficit $(k\|q(m)\|)^2 - \|g\|^2$ by $2k\,\mathrm{lo}(\eta, l)(\mathrm{hi}(\eta, l) - \mathrm{lo}(\eta, l))$ for every sample index $m \in \{1, \dots, k\}$ (`P.M22820`, lines 66–69). Since $k \ge 3 > 0$, specializing to the first sample $m = 1$ and substituting the $\sigma$-independent norm $\|q(1)\| = \nu$ rearranges directly into
$$
(k\nu)^2 - 2k\,\mathrm{lo}(\eta, l)\bigl(\mathrm{hi}(\eta, l) - \mathrm{lo}(\eta, l)\bigr) \le \|g\|^2
$$
(`P.M22820`, lines 74–78).

## Cancellation of the Sample Count in the Metric Bound

The key mechanism behind the metric bound is that normalizing by the total radial factor $c = k\,\mathrm{lo}(\eta, l) > 0$ makes the ceiling $k = \lceil l \rceil$ cancel identically at the end (`P.M22820`, lines 91–97). The second tower estimate places $c^{-1} \cdot g$ within distance $\eta\sqrt{2\delta(\eta)}/k$ of an interpolated pair whose first coordinate retreats by $1/k$ from level $j+1$ along $\mathrm{mix}(E_1, E_2, \sigma)$ and whose second coordinate advances by $1/k$ from level $j$ along $E_2$ (`P.M22820`, lines 70–73). Both parameters $1/k$ and $1 - 1/k$ lie in $[0, 1]$ (`P.M22820`, lines 81–83).

To measure how far this interpolated pair moves from the endpoint sum, observe that for any $\alpha \in [0, 1]$, rewriting $x = (1-\alpha)\cdot x \oplus \alpha\cdot x$ and applying subadditivity of distance under $\oplus$ together with radial homogeneity gives the linear contraction bound
$$
d\bigl((1-\alpha)\cdot x \oplus \alpha\cdot y,\, x\bigr) \le \alpha\, d(y, x)
$$
(`P.M22820`, lines 14–23). Adjacent tower levels are separated by $\sqrt{\delta(\eta)}$ (`P.M22820`, lines 86–88), so each interpolated summand lies at most $\frac{1}{k}\sqrt{\delta(\eta)}$ from its target level (`P.M22820`, lines 84–90). Combining the tower proximity bound with both segment displacements via the triangle inequality and subadditivity of $\oplus$ yields
$$
d(c^{-1}\cdot g,\, \text{endpoint}) \le \frac{\eta\sqrt{2\delta(\eta)}}{k} + \frac{2\sqrt{\delta(\eta)}}{k}
$$
(`P.M22820`, lines 100–102). Undoing the normalization by scaling both points by $c = k\,\mathrm{lo}(\eta, l)$ multiplies every $1/k$ factor by $k$, cancelling $k$ cleanly (`P.M22820`, lines 98–99, 112–122):
$$
d\bigl(g,\, k\cdot q(\sigma)\bigr) \le \mathrm{lo}(\eta, l)\bigl(\eta\sqrt{2} + 2\bigr)\sqrt{\delta(\eta)}.
$$
From $\eta = t^{-2} \le 1/2$ and $\sqrt{2} \le 2$ one obtains $\eta\sqrt{2} \le 1$, so the prefactor $\eta\sqrt{2} + 2$ is bounded by $3$; meanwhile $\delta(\eta) \le \eta = t^{-2}$ yields $\sqrt{\delta(\eta)} \le t^{-1}$. Multiplying by $\mathrm{lo}(\eta, l) \le l$ collapses the bound to $3l/t$ (`P.M22820`, lines 103–111, 123–127).

## Simultaneous Transport Through the Lift Map

Finally, the lift map preserves degree, radial norm, metric distances, and $\mathbb{R}_{\ge 0}$-scaling, and commutes with evaluation whenever the sample indices are distinct modulo $p$ (`P.M22820`, lines 130–139).

Because $k \le p$ already ensures injectivity of $1, \dots, k$ in $\mathbb{Z}/p\mathbb{Z}$, pushing $q$ forward sends the sample evaluation of $q$ directly to the sample evaluation of its image while preserving every norm, degree, and distance appearing in the definition of a good reference family. Thus the source family and its lifted image are simultaneously good with identical radial norm and quadratic penalty (`P.M54950`, lines 63–66; `P.M22820`, lines 130–141).
