# Energy Descent for Approximate Fixed Points

Constructing an approximate fixed point across $n$ coupled scales requires balancing two opposing demands: averaging along a coordinate must contract local residuals without corrupting previously established invariance, and the iteration must terminate before the rationality, height, and exceptional-set parameters blow up. The argument resolves both tensions by combining coordinate-name refreshing with quadratic energy descent in a Hadamard space (`P.M09101`, lines 115–254; `P.M46881`, lines 237–339).

## 1. Box Separation and Fresh Terminal Coordinates

Each position in a chain of $n$ boxes carries a size $q_i \ge 2$ and an independent coordinate label $l_i \in \mathbb{N}$, encoded as the pair $(q_i - 2, l_i)$. Whenever the sizes satisfy the gap condition
$$2 q_{i+1} J^{45} \le q_i \qquad (J \ge 1),$$
adjacent sizes are necessarily distinct (`P.M09101`, lines 131–147), so adjacent box names are distinct regardless of the labels chosen (`P.M09101`, lines 14–22). Because any finite support set $I$ leaves infinitely many unused labels at every size, one may always replace the terminal label $l_n$ so that the terminal name lies outside $I$ while keeping the initial labels $l_0, \dots, l_{n-1}$ untouched (`P.M09101`, lines 24–28).

Crucially, the local coordinate evaluation and discrepancy bounds depend only on the restriction of the ambient configuration to the initial $n$ names (`P.M09101`, lines 30–34, 45–55). Refreshing the terminal name therefore preserves the entire lift state—rationality, support in $I$, invariance on $I$, and all local comparison estimates—while supplying an independent fresh coordinate outside $I$ for the next averaging step. Starting from the constant-zero labeling and letting $I$ be the image of its initial $n$ names constructs a valid initial chain (`P.M09101`, lines 154–161).

## 2. Hadamard Convexity and One-Step Energy Loss

The descent tracks the squared distance $E(u) = d(u, 0)^2$ in a Hadamard space. By the Bruhat–Tits CN inequality, a midpoint $m$ of $x, y$ satisfies
$$d(m, o)^2 + \frac{1}{4} d(x, y)^2 \le \frac{1}{2}\bigl(d(x, o)^2 + d(y, o)^2\bigr),$$
so two points within radius $r$ of $o$ admit a midpoint whose squared radius drops by at least $\frac{1}{4} d(x, y)^2$ (`P.M46881`, lines 237–248). Applying this convexity across an averaging family of size $m \ge \ell$ yields an updated lift $u'$ of energy $E(u') \le Y$ together with a defect $\Psi$ controlling the $i$-th residual by $\sqrt{\Psi} + 2e + 5$ and satisfying
$$\Psi \le r^2 - Y + \frac{4r^2}{m}, \qquad r \le \nu + 2, \qquad \nu = d(u, 0) \le \frac{3}{2}\ell t$$
(`P.M46881`, lines 237–248, 252–339). Under $\ell \ge 10^6$ and $t \ge 4$, the bound $r \le 2\ell t$ controls the finite-sample term by $4r^2/m \le 16\ell t^2$ and the radius expansion by $4\nu + 4 \le 7\ell t^2$, giving
$$E(u') \le E(u) - \Psi + 23\ell t^2.$$
Whenever a defect exceeds the threshold $\eta^2 = (\varepsilon \ell / t)^2$ and the scale hierarchy guarantees $46\ell t^2 \le \eta^2$, the additive error $23\ell t^2$ consumes at most half of $\eta^2$, forcing a strict energy drop:
$$E(u') + \frac{\eta^2}{2} \le E(u)$$
(`P.M46881`, lines 237–248; `P.M09101`, lines 235–246).

## 3. Cumulative Budget and Numerical Hierarchy

At stage $k$, the invariant tracks linear parameter growth—rationality radius $\ell t^2 + 4k$, height $\ell^2 + k\ell^4$, exceptional-set measure $2k\ell^{-3}$, local error $1 + 5k$, and discrepancy $2k$—coupled with the energy budget
$$d(u, 0)^2 + k \cdot \frac{(\varepsilon\ell/t)^2}{2} \le \left(\frac{\ell t}{10}\right)^2$$
(`P.M09101`, lines 57–60). At $k = 0$, an initial approximation within $\ell^{-1} \le t/20$ of a base point of norm at most $t/20$, rescaled by at most $\ell$, has squared norm at most $(\ell t / 10)^2$, establishing the base stage (`P.M09101`, lines 185–211). Since $d(u, 0)^2 \ge 0$, every admissible stage automatically obeys the stage-count bound
$$50\varepsilon^2 k \le t^4, \qquad\text{so}\qquad k \le \left\lfloor \frac{t^4}{50\varepsilon^2} \right\rfloor$$
(`P.M09101`, lines 212–223).

The numerical lemma (`P.M09101`, lines 63–104) proves that the single scale separation $t^6 \le \varepsilon^3 \ell$ (with $t \ge 100$, $0 < \varepsilon \le 1$, and $1 \le n \le t$) makes $50\varepsilon^2 k \le t^4$ strong enough to absorb every growing quantity simultaneously:
- **Radius and height control:** $4k \le \ell t^2$ and $\ell^2 + k\ell^4 \le \ell^5$, keeping every stage within the hypotheses of the coordinate step.
- **Threshold dominance:** $46\ell t^2 \le (\varepsilon\ell/t)^2$, ensuring that any large defect pays for an energy drop of $\frac{1}{2}(\varepsilon\ell/t)^2$.
- **Residual and measure control:** $10k + 7 \le \varepsilon\ell/t$, $2k\ell^{-3} \le \varepsilon$, and $n(2k\ell^{-3} + 2\ell^{-3}) \le \varepsilon$, controlling both the accumulated error $2(1 + 5k) + 5 = 10k + 7$ and the union of $n$ exceptional sets.
- **Scale reciprocals:** $\ell^{-1} \le t / 20$, closing the initial energy estimate.

## 4. Dichotomy and Forced Termination

Each stage $k$ faces a sharp dichotomy (`P.M09101`, lines 224–253). If some coordinate $i$ has a large defect $\Psi > (\varepsilon\ell/t)^2$, choosing its averaged lift lowers the energy by at least $\frac{1}{2}(\varepsilon\ell/t)^2$, adjoins the previously fresh terminal name to $I$, and refreshes the terminal name outside the enlarged support to re-establish the invariant at stage $k + 1$.

If instead $\Psi \le (\varepsilon\ell/t)^2$ for every coordinate $i$, then each coordinate residual is bounded by
$$\sqrt{\Psi} + 2(1 + 5k) + 5 \le \frac{\varepsilon\ell}{t} + (10k + 7) \le \frac{2\varepsilon\ell}{t}$$
outside an exceptional set of measure $2k\ell^{-3} + 2\ell^{-3}$. Taking the finite union over all $n$ coordinates yields an approximate fixed point with exceptional measure at most $\varepsilon$ (`P.M09101`, lines 247–253). Because no stage can exceed $\lfloor t^4 / (50\varepsilon^2) \rfloor$, the bounded iteration principle (`P.M09101`, lines 106–113) excludes an infinite descent and guarantees that the second branch is reached in finitely many steps.
