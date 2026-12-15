# Two-Point Cone Identities and Normalized Test Families

## 1. Exact Endpoint Identities in Hadamard Metric Cones

In a Hadamard metric cone $X$ with doubled geodesic midpoint $x \boxplus_2 y = 2 \cdot \mathrm{mid}(x, y)$ and polar
pairing $\langle x, y \rangle = \tfrac{1}{2}(\|x\|^2 + \|y\|^2 - d(x, y)^2)$, every triangle anchored at the cone tip
is isometric to a Euclidean triangle. Hence the cone norm obeys the exact parallelogram law
$\|x \boxplus_2 y\|^2 = \|x\|^2 + \|y\|^2 + 2\langle x, y \rangle$ while the endpoint distance satisfies
$d(x, x \boxplus_2 y) = \|y\|$. Substituting both identities into the polar formula (`P.M93263`, lines 14–15) gives
$$\langle x, x \boxplus_2 y \rangle = \|x\|^2 + \langle x, y \rangle.$$
Equivalently, Hadamard super-additivity $\langle z, x \rangle + \langle z, y \rangle \le \langle z, x \boxplus_2 y \rangle$
becomes tight when summed at $z = x$ and $z = y$, because the right-hand side equals $\|x \boxplus_2 y\|^2$. Expanding
$d(x \boxplus_2 y, 2x)^2$ via polarization and substituting the polar expansion cancels every $\|x\|^2$ and cross-term
(`P.M93263`, lines 17–19), yielding the translation-like isometry
$$d(x \boxplus_2 y, 2x)^2 = d(x, y)^2.$$

## 2. Shift-Invariant Tower Collapse and Orthogonal Cancellation

These identities compute uniform invariants along level $j$ of a tower $G_0, \dots, G_n$ evaluated on affine lines
$E_\sigma = E_1 + \sigma E_2$ driven by independent uniform variables $(E_1, E_2)$ (`P.M93263`, lines 42–110). Set
$U(E) = G_{j+1}(E) \boxplus_2 G_j(E)$ and $f(\sigma) = r \cdot (G_{j+1}(E_\sigma) \boxplus_2 G_j(E_2))$. Using level
monotonicity ($G_j \preceq G_{j+1}$), self-dominance ($U \preceq U$), and independence of consecutive line evaluations
(`P.M93263`, lines 42–57), integer induction shifts $f(0) \boxplus_2 f(-1)$ to any $\sigma \in \mathbb{Z}$ (`P.M93263`, lines 61–110):
$$f(0) \boxplus_2 f(-1) = r \cdot \bigl(U(E_\sigma) \boxplus_2 U(E_2)\bigr).$$

Since $E_\sigma$ and $E_2$ are independent, the orthogonal span decomposition (`P.M93263`, lines 25–36) splits both
$\langle \cdot, \cdot \rangle$ and $d(\cdot, \cdot)^2$ additively across the two fibers (`P.M93263`, lines 133–147).
On the $E_\sigma$-fiber, $a = G_{j+1}(E_\sigma)$ and $b = G_j(E_\sigma)$ satisfy $\|a\|^2 = (j+1)w$ and $\|b\|^2 = jw$;
on the $E_2$-fiber, the roles reverse for $c = G_j(E_2)$ and $d = G_{j+1}(E_2)$ ($\|c\|^2 = jw$, $\|d\|^2 = (j+1)w$).
Both fibers have step displacement $d(a, b)^2 = d(c, d)^2 = w$ and hence identical polar pairings
$\langle a, b \rangle = \langle c, d \rangle = jw$. Applying the two endpoint identities (`P.M93263`, lines 14–19)
componentwise and scaling by $r^2$ (`P.M93263`, lines 125–147) yields
$$\langle f(\sigma), f(0) \boxplus_2 f(-1) \rangle = r^2(4j+1)w = 2q_j^2 - r^2 w, \qquad d\bigl(f(0) \boxplus_2 f(-1), 2f(\sigma)\bigr)^2 = 2r^2 w,$$
where $q_j = r\sqrt{(2j+1)w}$ (`P.M93263`, lines 137–138). Reversing the base level across the two independent fibers
balances the norm contributions so that both invariants depend only on $(j, r, w)$ and are independent of $\sigma$.

## 3. Normalized Test Families and Quadratic-to-Linear Deficit Conversion

Given a constant-norm target $q(\sigma)$ ($\|q(\sigma)\| = \nu > 1$) and an unnormalized interpolant $g(\sigma)$ of
constant norm $G = \|g(\sigma)\|$ obeying $G \le \sum_{i=1}^k \|q(i)\| = k\nu$, $(k\nu)^2 - G^2 \le 2kE$, and
$d(g(\sigma), k \cdot q(\sigma)) \le 3l/t$ with $l \le k$ (`P.M46390`, lines 98–116), rescaling $f(\sigma) = k^{-1} \cdot g(\sigma)$
gives constant norm $N = k^{-1} G$ and, by radial homogeneity, $d(f(\sigma), q(\sigma)) \le (l/k)(3/t) \le 3/t$.

Assuming $3/t \le 2$, the triangle inequality at the cone tip implies $\nu - k^{-1} G \le 2$, hence $G \ge k(\nu - 2)$
and $k\nu + G \ge 2k(\nu - 1) > 0$ (`P.M46390`, lines 118–135). Since $k\nu - G \ge 0$, factoring
$(k\nu)^2 - G^2 = (k\nu - G)(k\nu + G)$ gives $2k(\nu - 1)(k\nu - G) \le 2kE$, canceling $k$ to yield the scale-free
linear deficit $k\nu - G \le E / (\nu - 1)$. Finally (`P.M46390`, lines 147–166), factoring $G \ge 0$ out of the raw
pairing sum over $h+2$ eligible test points $a_v$, substituting $k\nu - G \le E/(\nu - 1)$, and multiplying by $k^{-1}$
via radial homogeneity of the polar pairing establishes the normalized bound
$$N\left(\sum_{v} \bigl(N - d(a_v, f(\mathrm{index}(v)))\bigr) - \frac{E}{\nu - 1}\right) \le \langle \mathrm{test}(a, \sigma), f(\sigma) \rangle.$$
