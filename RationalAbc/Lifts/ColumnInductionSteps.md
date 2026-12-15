# Column Induction Endpoints: Initial Construction and Final Lift Extraction

The column induction over $j \le n$ lowers a shift parameter from $r = j$ to $r = 0$ while the error factor
$F$ grows by powers of $\Theta = t^{2a+2}$. Its two boundary theorems—constructing the starting column at
$(r, F) = (j, 1)$ (`P.M41983`, lines 9–196) and extracting an unscaled rational lift from the completed
column at $(r, F) = (0, \Theta^j)$ (`P.M56764`, lines 9–143)—rely on a rigid hierarchy of scale inequalities,
radial homogeneity of the metric cone, and subadditive accounting of finite exceptional sets.

## 1. Initial Column Construction (`P.M41983`, lines 13–196)

At $j = 0$, the lower and upper reference maps both vanish, so the identically zero local family and zero
rational lift satisfy equivariance, proximity, defect, and approximation with an empty exceptional set
(`P.M41983`, lines 105–117).

For $1 \le j \le n$, reversing the index to $i = n - j \in \{0, \dots, n-1\}$ aligns the step with the
decreasing moduli $N_k = \mathrm{level}(3n + 51 - k)$, which satisfy $N_{k+1} J^{45} \le N_k$, dominate the
source scale $m = 2\,\mathrm{level}(2n + 50)$ by a factor $J^5$, and obey $\log N_i \le \log N_0 \le t^2/n \le J$
(`P.M41983`, lines 99–104, 130–166). Restricting the enlarged finite chart to its $i$-th slot defines a
cyclic projection into $\mathbb{Z}/N_i\mathbb{Z}$ (`P.M41983`, lines 118–124). Because the prepared seed
center sits at the contracted radius $\lambda_{\mathrm{lo}} = \lambda(1 - \eta/4)$ with $\eta = t^{-2} \le 1$,
rescaling by $\rho = \lambda / \lambda_{\mathrm{lo}}$ amplifies distances by at most $2$ (`P.M41983`,
lines 81–89). Equivariance and radial homogeneity of evaluation and embedding transport the center and its
lift to radius $\lambda$ with error at most $\rho\tau$, where $\tau = \varepsilon\lambda / t$ (`P.M41983`,
lines 167–179).

The scale bounds $t \ge 10^6(n+1)$, $t\varepsilon \le 1$, and $t^6 \le \varepsilon\lambda$ force
$t\varepsilon \le \sqrt{t\varepsilon}$ and $(24n + 7)\tau \le t\tau = \varepsilon\lambda \le \sqrt{t\varepsilon}\,\lambda$
(`P.M41983`, lines 13–79). Hence the lower bound $2\tau + 1$ and the upper bound $24n\tau + 1$—comparing the
constructed map to zero because the $j$-th shift of level $j$ vanishes (`P.M41983`, lines 190–194)—both lie
below $\sqrt{t\varepsilon}\,\lambda$, while the defect and lift errors $\rho\tau + 24n\tau + 5$ and
$\rho\tau + 24n\tau + 4$ fall below $2\varepsilon\lambda$ and $\varepsilon\lambda$. Since $\lambda^{-1} \le \varepsilon$,
combining the exception sets of costs $2\varepsilon$ and $2\varepsilon + 3\lambda^{-1}$ stays within $9\varepsilon$,
and the rational radius and height bounds collapse into $6\lambda t^2$ and $3\lambda^{255}$ (`P.M41983`, lines 180–196).

## 2. Unscaling and Refining the Completed Column (`P.M56764`, lines 11–143)

When the shift reaches $j - j = 0$, the shifted high column coincides with the unshifted high column
(`P.M56764`, lines 11–13). The mechanism driving the local distance down to $O(\delta\lambda)$ (for
$\delta = t^{-a}$) is the normalization $\Theta^{n+1}\sqrt{t\varepsilon} = 1$ paired with the algebraic
identity $\Theta\delta^2 = t^2$: for $j \le n$, setting $X = \Theta^j\sqrt{t\varepsilon}$ gives
$X t^2 = (X\Theta)\delta^2 \le \delta^2$, whence $10000 X \le \delta^2$ (`P.M56764`, lines 37–53). Moreover,
$Y = \Theta^j\varepsilon \le X$, and nonnegativity of $L(\eta) = \log\bigl((4+\eta)/(4-\eta)\bigr)$ on $[0, 3]$
bounds the logarithmic differential $\Delta = j(L(\eta') - L(\eta))$ by $\delta^2 / 4$ (`P.M56764`, lines 15–16, 76–93).

Feeding these estimates into the squared-distance comparison yields
$D^2 \le \lambda^2(\delta^2/4) + \lambda^2(12X + 9X^2) \le \lambda^2(\tfrac{1}{4} + \tfrac{21}{10000})\delta^2 \le (\tfrac{3}{5}\delta\lambda)^2$,
so $D \le \tfrac{3}{5}\delta\lambda$ (`P.M56764`, lines 94–114). Scaling the lift $u$ by $\lambda^{-1}$ and
applying radial homogeneity with the triangle inequality removes the factor $\lambda$, giving error
$\Theta^j\varepsilon + \tfrac{3}{5}\delta \le \tfrac{61}{100}\delta$ outside a union of exception sets of cost
$18\Theta^j\varepsilon \le \delta/100$ (`P.M56764`, lines 115–134). Rational refinement adds $3\lambda^{-1}$
to the cost and $4\lambda^{-1}$ to the error—both absorbed into $\delta$ via $100 \le \delta\lambda$—while
$\Theta^j \le \lambda$ and $3 \le \lambda$ contract $\lambda^{-1}(3\Theta^j\lambda^{255})$ to $\lambda^{256}$
(`P.M56764`, lines 129–143).
