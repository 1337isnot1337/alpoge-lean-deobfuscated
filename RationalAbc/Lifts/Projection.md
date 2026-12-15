# Closest-Point Projection in Hadamard Spaces

**File:** `RationalAbc/Lifts/Projection.lean` · **Sources:** MIT Project 11 (`P.M03765`, `P.M08623`, `P.M16536`, `P.M29940`)

## Why This Construction Works

In Euclidean space, projecting onto a closed convex set relies on the parallelogram law and compactness of closed balls. A Hadamard space $X$ (a complete metric space satisfying the CN inequality) has neither linear structure nor local compactness. The entire projection theory survives because the CN inequality acts as a **strict, metric-only substitute for the parallelogram law** along every geodesic segment.

## 1. Closed Convexity and Inherited Geometry

A subset $K \subseteq X$ is **geodesically convex** (`GeodesicConvex`) if it contains the entire geodesic $\gamma_{x,y}(t)$ for all $x, y \in K$ and $t \in [0, 1]$. Pairing this with closedness and nonemptiness (`ClosedConvex`) supplies three ingredients:
- **Nonemptiness** ensures the squared-distance infimum $r = \inf_{u \in K} d(z, u)^2$ is finite.
- **Convexity** keeps midpoints $\operatorname{mid}(x, y) \in K$ (for existence) and short geodesic perturbations in $K$ (for the first-variation angle bound).
- **Closedness** traps limits of Cauchy sequences inside $K$, so $K$ itself inherits a `HadamardSpace` structure (`ClosedConvex.hadamardSpace`).

## 2. Existence Without Compactness

Minimize $u \mapsto d(z, u)^2$ rather than $d(z, u)$. If $x, y \in K$ nearly achieve the infimum $r$, their midpoint $m = \operatorname{mid}(x, y)$ also lies in $K$, so $d(z, m)^2 \ge r$. Plugging $m$ into the CN inequality forces the midpoint defect to bound the separation of $x$ and $y$ (`minimizing_pair_bound`):
$$d(x, y)^2 \le 2\bigl(d(z, x)^2 - r\bigr) + 2\bigl(d(z, y)^2 - r\bigr).$$
Any minimizing sequence therefore satisfies $d(x_m, x_n) < \varepsilon$ as soon as $d(z, x_k)^2 < r + \varepsilon^2 / 4$ (`minimizing_cauchySeq`). Completeness produces a limit $p$, closedness keeps $p \in K$, and continuity of distance makes $p$ a minimizer (`exists_closestPoint`).

## 3. From Quadrilateral Bound to Sharp Reshetnyak

Applying CN from $b$ and $d$ to the diagonal midpoint $m = \operatorname{mid}(a, c)$, then eliminating $m$ via $d(b, d)^2 \le (d(b, m) + d(d, m))^2 \le 2d(b, m)^2 + 2d(d, m)^2$, yields the **CAT(0) quadrilateral inequality** (`quadrilateral_inequality`):
$$d(a, c)^2 + d(b, d)^2 \le d(a, b)^2 + d(b, c)^2 + d(c, d)^2 + d(d, a)^2.$$
This has a quadratic RHS $a^2 + b^2$ where $a = d(x, x')$ and $b = d(y, y')$, whereas nonexpansiveness requires the sharp **Reshetnyak bound** $2ab$. The key observation is that the four-point quantity
$$Q(x, x'; y, y') := d(x, y')^2 + d(x', y)^2 - d(x, y)^2 - d(x', y')^2$$
**telescopes additively** when either segment is split at an interior geodesic point $m$. Assuming $b \le a$, one subdivision contracts any uniform excess $e(a^2 + b^2)$ by a factor of $4/5$ (`reshetnyak_improve_ordered`):
- **Long regime ($a \ge 2b$):** Bisect $[x, x']$. The quadratic error becomes $\frac{1}{2}a^2 + 2b^2 \le \frac{4}{5}(a^2 + b^2)$ because $a^2 \ge 4b^2$.
- **Balanced regime ($b \le a \le 2b$):** Peel off a subsegment $[x, m]$ of length $b$. On that equal-length piece, the quadrilateral inequality already gives the sharp bound $b^2 + b^2 = 2b^2$ with **zero error**; the remainder has error $(a - b)^2 + b^2 \le \frac{4}{5}(a^2 + b^2)$.

Iterating gives excess $\le (4/5)^n(a^2 + b^2) \to 0$, proving `reshetnyak_inequality`.

## 4. Angle Inequality, 1-Lipschitzness, and Downstream Lift Engine

Comparing $p = \operatorname{proj}_K(z)$ against $\gamma_{p, u}(t) \in K$ as $t \to 0^+$ yields the **Pythagorean / obtuse-angle inequality**
$$d(z, p)^2 + d(p, u)^2 \le d(z, u)^2 \qquad (\forall u \in K),$$
which immediately implies uniqueness of $p$. From here, two one-line corollaries drive the downstream lift estimates:
- **1-Lipschitzness (`preserve_distance_under_projection`):** Adding the Pythagorean inequalities at $x$ and $y$ gives $2 d(p_x, p_y)^2 \le Q(x, y; p_x, p_y) \le 2 d(x, y) d(p_x, p_y)$ by Reshetnyak, so $d(p_x, p_y) \le d(x, y)$.
- **Cross-point energy bound (`P.M29940` `w499501`/`w813468`):** Adding `quadrilateral_inequality` on $(u, p_u, p_y, y)$ to the Pythagorean inequality at $y$ (against $p_u \in K$) cancels all three intermediate distances to give
$$d(u, \operatorname{proj}_K y)^2 \le d(u, \operatorname{proj}_K u)^2 + d(u, y)^2.$$
This directly powers the intersection-projection bound (`w820849`), `energy_step`, and Bruhat-Tits fixed-point / barycenter estimates (`w837217`, `w474567`).

## MIT Project 11 Source Map

| Reading Edition (`Projection.lean`) | MIT Source & Lines | Role |
| :--- | :--- | :--- |
| `GeodesicConvex`, `ClosedConvex` | `P.M03765` L56–66; `P.M08623` L21–29 | Convexity & projection hypotheses |
| `ClosedConvex.hadamardSpace` | `P.M08623` L27–29; `P.M03765` L74–75 | Closed convex subsets are Hadamard |
| `quadrilateral_inequality` | `P.M03765` L37–38, L43–45; `P.M29940` L21 (`w282220`) | CAT(0) four-point diagonal bound |
| `reshetnyak_inequality` | `P.M03765` L21–23 | Sharp $2 d(x, x') d(y, y')$ four-point bound |
| `exists_closestPoint` (+ Cauchy helpers) | `P.M08623` L27–49, L65–69; `P.M16536` | CN midpoint defect & completeness |
| Pythagorean angle & cross-point bound | `P.M29940` L19–24 (`w499501`, `w158376`, `w441289`), L38–39 (`w813468`) | Uniqueness, 1-Lipschitzness, `w820849` |
