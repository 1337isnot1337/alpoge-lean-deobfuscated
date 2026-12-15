# Weighted Sums, Radial Defects, and Normalized Averages in a Metric Cone

The scalar estimates in MIT Project 11 (`P.M27142`, lines 15–72; `P.M55760`, `w887932` as cited at `P.M27142`, line 29) explain how a family of $H + 2$ weighted lifts can be aggregated without inflating either the radial norm or the cumulative error. Two distinguished slots carry weight $1$, while $H = \lceil t^7 \rceil_+$ auxiliary slots carry weight $1/2$, producing total weight $T = 2 + H/2$ (`P.M27142`, `w941356`, lines 15–16).

## 1. Scale Hierarchy and Power-Budget Closure

Under the asymptotic regime $t \ge 10^6$ and $t^{20} \le l$, the ceiling bound $H < t^7 + 1$ yields
$$H + 2 < t^7 + 3 \le 4 t^7 \le t \cdot t^7 \le t^7 \cdot t^{13} = t^{20} \le l$$
(`P.M27142`, `v728609`, lines 18–25). The extra factor $t^{13}$ absorbs both the ceiling rounding and the two full-weight slots, forcing $H + 2 \le l$. This single comparison closes two downstream power budgets:

- **Geometric radius budget** (`P.M27142`, `v582706`, lines 45–50): whenever $0 \le R \le l^2$ and $l \ge 3$, the displaced sum satisfies $(H + 2) R + 2(H + 2) \le l^3 + 2l \le 3 l^3 \le l^4$.
- **Quartic reduction threshold** (`P.M27142`, `w382677`, lines 52–64): with $T, c \le l$, $l \ge 2$, $l^7 \le J$, and $D_1, D_2 \le J^2 / 2$, the weighted error collapses cleanly:
  $$T c (D_1 + D_2 + l^5) \le l^2 (J^2 + l^5) = l^2 J^2 + l^7 \le J^3 + J \le 2 J^3 \le J^4.$$
  This bound supplies the quartic hypothesis needed to invoke the reduction step (`P.M27142`, lines 99–101).

## 2. Linear Overhead Absorption and Radial-Defect Propagation

At a given place, each lift $a_v$ lies within distance $2$ of the rescaled reference point $w_v \cdot y_v$ of cone norm $w_v r$, so the triangle inequality gives $|a_v| \le 2 + w_v r$ (`P.M27142`, lines 134–139). Summing over all $H + 2$ slots separates the additive perturbation from the weighted radius (`P.M27142`, `w849655`, lines 27–31):
$$S := \sum_v |a_v| \le 2(H + 2) + \left(2 + \frac{H}{2}\right) r.$$

Why does the additive term $2(H + 2)$ never degrade the scaling in $T$? Because $H \ge 0$ implies $2(H + 2) + 5T = 14 + \frac{9}{2} H \le 28 + 7H = 14 T$. Whenever $r \le \nu + 5$, the linear overhead is absorbed entirely into a constant shift of the radius: $S \le T (\nu + 14)$ (`P.M27142`, `w657519`, lines 41–43).

In the lift-combination estimate (`P.M27142`, line 107), radial loss enters through the bilinear product $N (S - N)$, where $N$ is the cone norm of the combined lift. The bound $N (S - N) \le T B$ (`P.M27142`, `w965740`, lines 33–39) works by a sign split on the defect $S - N$:

- If $S \le N$, then $N (S - N) \le 0 \le T B$ immediately from $N, T, B \ge 0$.
- If $S > N$, then $0 \le N < S \le T a$ and $S - N \le L$ give $N (S - N) \le (T a) L = T (a L) \le T B$.

Crucially, $T$ factors out linearly rather than quadratically, matching the leading prefactor $T c$. Finally, for $T c \ge 1$ and $l \ge 2$, the inequality $l^5 + l^{15} \le 2 l^{15} \le l^{16} \le l^{21}$ allows the standalone $l^{15}$ term to be folded inside $T c l^{21}$, yielding $D \le S + L F + l^{15} \le T c (D_1 + D_2 + \sigma L + l^{21})$ (`P.M27142`, `w813744`, lines 66–72).

## 3. Why the Normalized Cone Average Contracts

In a metric cone equipped with the polar pairing $2\langle x, y \rangle = |x|^2 + |y|^2 - d(x, y)^2$, completing the square on the radial error $(|a_v| - w_v r)^2 \ge 0$ inside $d(a_v, w_v \cdot y)^2 = |a_v|^2 + w_v^2 |y|^2 - 2 w_v \langle a_v, y \rangle$ yields, for every $r \in \mathbb{R}$,
$$2 r |a_v| - w_v r^2 + w_v |y|^2 - 2 \langle a_v, y \rangle \le \frac{d(a_v, w_v \cdot y)^2}{w_v}.$$

Summing over $v$, multiplying by $T = \sum_v w_v > 0$, and setting $r = S / T$ maximizes the quadratic $2 r S - T r^2$ at $S^2 / T$, recovering the exact Cauchy–Schwarz lower bound $\sum_v |a_v|^2 / w_v \ge S^2 / T$. Applying polar superadditivity $\sum_v \langle a_v, y \rangle \le \langle \operatorname{comb}(a), y \rangle$ alongside the rescaling identity
$$T^2 d(T^{-1} \cdot \operatorname{comb}(a), y)^2 = |\operatorname{comb}(a)|^2 + T^2 |y|^2 - 2 T \langle \operatorname{comb}(a), y \rangle$$
produces the exact radial-defect conservation inequality
$$T^2 d(T^{-1} \cdot \operatorname{comb}(a), y)^2 + (S + |\operatorname{comb}(a)|)(S - |\operatorname{comb}(a)|) \le T \sum_v \frac{d(a_v, w_v \cdot y)^2}{w_v}.$$

Because $(S + |\operatorname{comb}(a)|)(S - |\operatorname{comb}(a)|)$ appears with a positive sign on the left, any radial shrinkage actively tightens the distance estimate:

- If $|\operatorname{comb}(a)| \ge R \ge 0$ and $S - |\operatorname{comb}(a)| \ge \delta \ge 0$, then $S + |\operatorname{comb}(a)| \ge 2R + \delta$, subtracting $(2R + \delta)\delta / T^2$ from the squared normalized distance bound.
- Dropping a nonnegative defect ($\delta = 0$) yields the weighted root-mean-square bound
  $$d(T^{-1} \cdot \operatorname{comb}(a), y) \le \sqrt{\frac{1}{T} \sum_v \frac{d(a_v, w_v \cdot y)^2}{w_v}},$$
  under which uniform slotwise proximity $d(a_v, w_v \cdot y) \le w_v \varepsilon$ contracts directly to $d(T^{-1} \cdot \operatorname{comb}(a), y) \le \varepsilon$.
