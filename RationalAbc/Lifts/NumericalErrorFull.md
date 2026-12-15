# Numerical Error Estimates and Weighted-Sum Normalization

In the lift construction of Alpöge–Anonymous–Claude (MIT Project 11), quantitative control of a lift step rests on two coupled real-analytic estimates: a four-term defect bound at a single indexed step (`P.M75567`, lines 7–236) and a normalization inequality for weighted combinations across full- and half-weight slots (`P.M97899`, lines 10–105). Both operate in the asymptotic regime $t \ge 10^6$, $\eta = t^{-2}$, $l \ge t^{20}$, $0 \le j < n \le t$, and $\varepsilon \le 2 t^{-5}$, with half-weight sample count $K = \lceil t^7 \rceil$ and one-step decay factor $\delta(t) = t^{-5}/\sqrt{t}$ (`P.M54950`, lines 21, 27).

## 1. Rescaling to the Inverse Square-Root Parameter

The key structural simplification is the substitution $u = t^{-1/2} \le 10^{-3}$ (`P.M75567`, lines 163–172), which turns every fractional exponent into an integer power of $u$:

- $\eta = u^4$, while the lower arithmetic scale $L = l(1 - \eta/4)$ satisfies $L \ge l/2$ and therefore $2 L u^{40} \ge 1$ (`P.M75567`, lines 173–181).
- The sample count obeys $K u^{14} \le (t^7 + 1) u^{14} = 1 + u^{14} \le 2$, and the approximation error $e = L\varepsilon + 6$ satisfies $e \le 2 L u^{10} + 6$ (`P.M75567`, lines 213–219).

Since $u^{10} \le 10^{-30}$, the hypothesis $1 \le 2 L u^{40}$ immediately implies $L u^{30} \ge 10^9$ (`P.M75567`, lines 7–14), and by monotonicity $L u^k \ge 10^9$ for all $k \le 30$. This single separation of scales guarantees that all additive constants ($6$, $14$, $15$) are negligible compared to $L u^{10}$, giving $e \le 3 L u^{10}$, $\nu \ge 10$, and $e \le \nu / 5$.

## 2. Logarithmic Width and the Arithmetic Interval Penalty

For the arithmetic interval $[L, U] = [l(1 - \eta/4),\, l(1 + \eta/2)]$, the logarithmic width $w = \int_{1-\eta/4}^{1+\eta/2} \frac{dx}{x} = \log\!\left(\frac{1+\eta/2}{1-\eta/4}\right)$ is trapped between the single-interval right- and left-endpoint Riemann rectangles of the decreasing function $1/x$:
$$\frac{3\eta/4}{1 + \eta/2} \;\le\; w \;\le\; \frac{3\eta/4}{1 - \eta/4} \;\le\; \eta \qquad (0 < \eta < \tfrac{1}{4}),$$
establishing both $w \ge \eta/2 = u^4/2$ and $w \le \eta$ (`P.M75567`, lines 131–144, 182–191). Multiplying the lower bound by $L^2$ converts the arithmetic penalty $D = L(U - L) = L^2 \frac{3\eta/4}{1-\eta/4}$ into a small perturbation of the reference mass $M = L^2 w$:
$$D \;\le\; (1 + \eta) M \;=\; (1 + u^4) M$$
because $(1+\eta)(1-\eta/4) - (1+\eta/2) = \frac{1}{4}\eta(1-\eta) > 0$ (`P.M75567`, lines 146–159).

## 3. Four-Term Error Budget at Step $j$

With $0 \le j < n \le t$, the index factor satisfies $1 \le 2j + 1 \le 2t$, so the reference norm $\nu = L\sqrt{(2j+1)w}$ is confined to $\frac{1}{2} L u^2 \le \nu \le 2 L u$ (`P.M75567`, lines 192–212). Consequently $X = \nu + e + 14$ obeys $X \le 3 L u$, $X \le 2\nu$, and $(X - (\nu - 1))/(\nu - 1) \le 4 u^7$. Multiplying $X$ into the four terms of the defect splits the total error against $M = L^2 w \ge \frac{1}{2} L^2 u^4$ (`P.M75567`, lines 81–129, 220–236):

1. **Interval penalty** (`P.M75567`, lines 16–35): $X \frac{D}{\nu - 1} \le (1 + u^4)(1 + 4 u^7) M = M + (u^4 + 4 u^7 + 4 u^{11}) M \le (1 + u) M$.
2. **Full-weight linear error** (`P.M75567`, lines 37–47): $X \cdot 4 e \le (3 L u)(12 L u^{10}) = 36 L^2 u^{11} \le \frac{u}{2} M$, since $36 u^6 \le 36 \cdot 10^{-18} \le \frac{1}{4}$.
3. **Half-weight quadratic error** (`P.M75567`, lines 49–66): $\frac{X}{\nu} K e^2 \le 2 \cdot 9 L^2 u^6 (K u^{14}) \le 36 L^2 u^6 \le \frac{u}{4} M$, since $36 u \le 0.036 \le \frac{1}{8}$.
4. **Slot perturbation allowance** (`P.M75567`, lines 68–79): multiplying by $u^{14}$ gives $X \cdot 9(K+2) u^{14} \le 9(3Lu)(2 + 2) = 108 L u \le \frac{u}{4} u^{14} M$, using $L u^{18} \ge 10^9 \ge 864$.

Summing the four pieces gives $(1 + u + \frac{u}{2} + \frac{u}{4} + \frac{u}{4}) M = (1 + 2u) M \le (1 + 3u) M = \left(1 + \frac{3}{\sqrt{t}}\right) L^2 w$, closing the single-step defect bound.

## 4. Weighted-Sum Normalization and the $\frac{7}{2}\delta(t)$ Margin

To combine two full-weight slots with $K$ half-weight slots (total radial weight $W = 2 + K/2 \ge 2$), the aggregate distance is normalized by $(W L)^{-1}$ (`P.M97899`, lines 45–105). Because $L = l(1 - t^{-2}/4) \ge l/2 \ge \frac{1}{2} t^{20}$ (`P.M97899`, lines 10–15), one has $W L \ge 1$, making $(W L)^{-1} \in (0, 1]$ a contraction (`P.M97899`, lines 49–68).

The triangle inequality aggregates two contributions (`P.M97899`, lines 69–103):

- An approximation error bounded by $W \big(L(\varepsilon_1 + \varepsilon_2) + 14\big)$, whose constant allowance becomes $14/L \le 28 t^{-20} \le 28 t^{-8}$ upon dividing by $W L$.
- A comparison distance bounded by $W \cdot 3 L \big(\delta(t) + t^{-8}\big)$, which contributes $3\delta(t) + 3 t^{-8}$ after normalization.

The two higher-order remainders total at most $31 t^{-8}$. Since $62 t^{-2} \le 62 \cdot 10^{-12} \le 1$ and $\sqrt{t} \le t$, they fit inside half of a single decay step (`P.M97899`, lines 17–41):
$$\frac{14}{L} + 3 t^{-8} \;\le\; 31 t^{-8} \;\le\; \frac{t^{-6}}{2} \;\le\; \frac{\delta(t)}{2}.$$
Adding this $\frac{1}{2}\delta(t)$ margin to the leading $3\delta(t)$ comparison term yields the normalized bound
$$(W L)^{-1} \cdot d_{\mathrm{total}} \;\le\; \varepsilon_1 + \varepsilon_2 + \frac{7}{2}\,\delta(t),$$
preserving the lift's quantitative error contraction without losing any powers of $t$.
