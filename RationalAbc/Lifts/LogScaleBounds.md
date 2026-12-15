# Logarithmic Widths and Lift Scale Bounds

The lift step combines two elementary analytic mechanisms: bounding the growth of logarithmic
interval widths via the concavity of $\log$, and collapsing large-scale polynomial and exponential
hypotheses into the concrete numerical thresholds needed by downstream estimates.

## 1. The Asymmetric Logarithmic Width (`P.M82248.lean:9–24`)

In `P.M82248.lean:11–18`, the proof of `w470457` works with the asymmetric logarithmic width
$$w_{\mathrm{asym}}(\eta) = \log\frac{1 + \eta/2}{1 - \eta/4}, \qquad \eta \in [0, 1].$$
Its Lipschitz increment bound (`w470457`, `P.M82248.lean:9–20`) asserts that for $0 \le \eta \le \eta' \le 1$,
$$w_{\mathrm{asym}}(\eta') - w_{\mathrm{asym}}(\eta) \le \eta' - \eta.$$
Because $\log x \le x - 1$ for all $x > 0$, rewriting the difference as a single logarithm reduces
the estimate to the rational inequality
$$\frac{(1 + \eta'/2)(1 - \eta/4)}{(1 - \eta'/4)(1 + \eta/2)} - 1 \le \eta' - \eta.$$
Clearing the positive denominator $(1 - \eta'/4)(1 + \eta/2)$, the slack between the right- and
left-hand sides factors directly into manifestly nonnegative terms:
$$(\eta' - \eta)\left(\frac{1 - \eta'}{4} + \frac{\eta(4 - \eta')}{8}\right) \ge 0.$$
Geometrically, the denominator $1 - \eta/4$ is crucial. At the origin, the slope is
$w_{\mathrm{asym}}'(0) = \frac{1}{2} + \frac{1}{4} = \frac{3}{4} < 1$, leaving a $\frac{1}{4}$ margin
that absorbs the rising derivative as $\eta' \to 1$, keeping the average slope at most $1$
across $[0, 1]$. Setting $\eta = 0$ immediately yields $0 \le w_{\mathrm{asym}}(\eta) \le \eta$
(`w433810`, `P.M82248.lean:22–24`).

## 2. Why the Symmetric Width Reverses the Inequality

Replacing $1 - \eta/4$ by $1 - \eta/2$ gives the symmetric width $w_{\mathrm{sym}}(\eta) = \log\frac{1 + \eta/2}{1 - \eta/2} = 2\operatorname{artanh}(\eta/2)$.
Applying $\log x \le x - 1$ to the ratio yields an exact rational identity,
$$\frac{(1 + \eta'/2)(1 - \eta/2)}{(1 - \eta'/2)(1 + \eta/2)} - 1 = \frac{\eta' - \eta}{(1 - \eta'/2)(1 + \eta/2)},$$
which implies $w_{\mathrm{sym}}(\eta) \le \frac{\eta}{1 - \eta/2} \le 2\eta$ on $[0, 1]$, but never $w_{\mathrm{sym}}(\eta) \le \eta$.
Indeed, $w_{\mathrm{sym}}'(0) = 1$ already saturates the linear slope at $0$, and strict convexity
on $(0, 1]$ forces $w_{\mathrm{sym}}(\eta) > \eta$. This reversal follows elementarily without power series:
- **Quadratic defect:** Applying $\log x \le x - 1$ to $(1 - \eta/2)/(1 + \eta/2)$ yields
  $\eta - w_{\mathrm{sym}}(\eta) \le \eta^2$, since $(1 - \eta + \eta^2)(1 + \eta/2) - (1 - \eta/2) = \frac{1}{2}(\eta^2 + \eta^3) \ge 0$.
- **Strict halving superadditivity:** Clearing denominators in $\left(\frac{1 + \eta/4}{1 - \eta/4}\right)^2 < \frac{1 + \eta/2}{1 - \eta/2}$
  leaves a cubic gap $\frac{1}{16}\eta^3 > 0$, giving $2w_{\mathrm{sym}}(\eta/2) < w_{\mathrm{sym}}(\eta)$ for $\eta \in (0, 1]$.
- **Archimedean squeeze:** Iterating halving gives $(n + 1)(\eta - w_{\mathrm{sym}}(\eta)) \le \eta^2$ for all $n \in \mathbb{N}$,
  forcing $\eta \le w_{\mathrm{sym}}(\eta)$; one more halving step upgrades this to $\eta < w_{\mathrm{sym}}(\eta)$ for $\eta > 0$.

## 3. Scale Cascades and Lift Thresholds (`P.M82248.lean:29–38`, `P.M54950.lean:15–19, 29–34`)

The lift estimates draw their numerical thresholds from two size hypotheses. From the cubic lower
bound $10^6(c + 1)^3 \le t$ (`w792905`, `P.M82248.lean:29–33`; `P.M54950.lean:17–18`) with $c \ge 0$,
monotonicity of powers on $[1, \infty)$ gives $(c + 1)^3 \ge c + 1 \ge 1$. Keeping one factor yields
the linear bound $10^6(n + 1) \le t$ (`w833325`, `P.M82248.lean:35–38`), while dropping it altogether
yields $t \ge 10^6 \ge 16 \ge 1$ (`P.M54950.lean:29–34`). Once $t \ge 1$, exponent monotonicity compresses
any large power bound $t^{g \cdot 530} \le J$ (`P.M54950.lean:15–19`; cf. $t \le \lambda \le J$ in `w737985`,
`P.M82248.lean:40–45`) to $t^{20} \le J$ whenever $g \ge 1$. Specializing to $g = 84n + 94 + c \ge 94$
establishes $10^6 \le t$, $16 \le t$, and $t^{20} \le J$ by pure order monotonicity, leaving the
logarithmic budget $5(2\log J + 4)^n \le \sqrt{t}$ (`P.M54950.lean:15–19`) untouched for subsequent stages.
