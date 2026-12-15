# Logarithmic Widths and Lift Scale Bounds

The lift step combines two elementary analytic mechanisms: bounding the growth of logarithmic
interval widths via the concavity of $\log$, and collapsing large-scale polynomial and exponential
hypotheses into the concrete numerical thresholds needed by downstream estimates.

## 1. The Asymmetric Logarithmic Width (`P.M82248.lean:9–24`)

The definition at `P.M68397`, line 17 gives the width used in `w470457`.
$$w_{\mathrm{asym}}(\eta) = \log\frac{1 + \eta/2}{1 - \eta/4}, \qquad \eta \in [0, 1].$$
Its Lipschitz increment bound (`w470457`, `P.M82248.lean:9–20`) asserts that for $0 \le \eta \le \eta' \le 1$,
$$w_{\mathrm{asym}}(\eta') - w_{\mathrm{asym}}(\eta) \le \eta' - \eta.$$
Because $\log x \le x - 1$ for all $x > 0$, rewriting the difference as a single logarithm reduces
the estimate to the rational inequality
$$\frac{(1 + \eta'/2)(1 - \eta/4)}{(1 - \eta'/4)(1 + \eta/2)} - 1 \le \eta' - \eta.$$
Clearing the positive denominator $(1 - \eta'/4)(1 + \eta/2)$, the slack between the right- and
left-hand sides factors directly into manifestly nonnegative terms:
$$(\eta' - \eta)\left(\frac{1 - \eta'}{4} + \frac{\eta(4 - \eta')}{8}\right) \ge 0.$$
Both terms in parentheses are nonnegative on the given interval.
Taking $\eta = 0$ gives the upper bound $w_{\mathrm{asym}}(\eta')\le\eta'$
in `w433810`. The ratio inside the logarithm is at least one, which
separately gives the lower bound $0\le w_{\mathrm{asym}}(\eta')$.

## 2. Why the Symmetric Width Reverses the Inequality

Replacing $1 - \eta/4$ by $1 - \eta/2$ gives the symmetric width $w_{\mathrm{sym}}(\eta) = \log\frac{1 + \eta/2}{1 - \eta/2} = 2\operatorname{artanh}(\eta/2)$.
Applying $\log x \le x - 1$ to the ratio yields an exact rational identity,
$$\frac{(1 + \eta'/2)(1 - \eta/2)}{(1 - \eta'/2)(1 + \eta/2)} - 1 = \frac{\eta' - \eta}{(1 - \eta'/2)(1 + \eta/2)},$$
which implies $w_{\mathrm{sym}}(\eta) \le \frac{\eta}{1 - \eta/2} \le 2\eta$ on $[0, 1]$. Equality with $\eta$ holds at zero.
Indeed, $w_{\mathrm{sym}}'(0) = 1$ already saturates the linear slope at $0$, and strict convexity
on $(0, 1]$ forces $w_{\mathrm{sym}}(\eta) > \eta$. This reversal follows elementarily without power series:
- **Quadratic defect:** Applying $\log x \le x - 1$ to $(1 - \eta/2)/(1 + \eta/2)$ yields
  $\eta - w_{\mathrm{sym}}(\eta) \le \eta^2$, since $(1 - \eta + \eta^2)(1 + \eta/2) - (1 - \eta/2) = \frac{1}{2}(\eta^2 + \eta^3) \ge 0$.
- **Strict halving superadditivity:** Clearing denominators in $\left(\frac{1 + \eta/4}{1 - \eta/4}\right)^2 < \frac{1 + \eta/2}{1 - \eta/2}$
  leaves a cubic gap $\frac{1}{16}\eta^3 > 0$, giving $2w_{\mathrm{sym}}(\eta/2) < w_{\mathrm{sym}}(\eta)$ for $\eta \in (0, 1]$.
- **Archimedean squeeze:** Iterating halving gives $(n + 1)(\eta - w_{\mathrm{sym}}(\eta)) \le \eta^2$ for all $n \in \mathbb{N}$,
  forcing $\eta \le w_{\mathrm{sym}}(\eta)$; one more halving step upgrades this to $\eta < w_{\mathrm{sym}}(\eta)$ for $\eta > 0$.

## 3. Numerical scale bounds

The construction in `P.M54950`, lines 15–19, supplies the hypotheses
$$10^6(c+1)^3 \le t,\qquad t^{530g}\le J,\qquad 5(2\log J+4)^n\le\sqrt t,$$
where $c$ is the order cutoff and $g=84n+94+c$.

The first two hypotheses suffice for `liftScaleBounds_of_size`.
Since $c\ge0$, the cubic factor is at least one, so $t\ge10^6\ge16$.
Now $t\ge1$ and $530g\ge20$, giving $t^{20}\le J$ by monotonicity.
The specialized lemma takes the logarithmic hypothesis to match the
application. Its proof does not use it.

A related calculation in `P.M82248`, lines 29–38, retains one copy of
$n+1$ from a cubic lower bound. The standalone calculation above drops
the whole cubic factor. These estimates address only the numerical
thresholds in `P.M54950`, lines 29–34.
