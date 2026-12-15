# Starting a column and extracting its rational lift

Fix $j\le n$. The induction lowers the shift $r$ from $j$ to $0$ and
increases the error factor $F$ from $1$ to $\Theta^j$, where
$\Theta=t^{2a+2}$. This file proves two conditional results at its endpoints.

* `initial_column` constructs a starting column for every such $j$
  (`P.M41983`, lines 9–196).
* `successor_column` takes a **completed** column and extracts a rational
  lift (`P.M56764`, lines 9–143). The intermediate induction steps are inputs.

The teaching version fixes one admissible scale. It assumes the upstream
estimates at that scale, including the local construction and comparison
rules. The original proof works eventually along a filter of scales.
Here the geometry uses one input type `E` for the level maps and takes
their compatibility and the relevant height exponents as data.

## 1. Initial Column Construction (`P.M41983`, lines 13–196)

At $j = 0$, the lower and upper reference maps both vanish, so the identically zero local family and zero
rational lift satisfy equivariance, proximity, defect, and approximation with an empty exceptional set
(`P.M41983`, lines 105–117).

For $1 \le j \le n$, reversing the index to $i = n - j \in \{0, \dots, n-1\}$ aligns the step with the
decreasing moduli $N_k = \mathrm{level}(3n + 51 - k)$, which satisfy $N_{k+1} J^{45} \le N_k$, dominate the
source scale $m = 2\,\mathrm{level}(2n + 50)$ by a factor $J^5$, and obey $\log N_i \le \log N_0 \le t^2/n \le J$
(`P.M41983`, lines 99–104, 130–166). Restricting the enlarged finite chart to its $i$-th slot defines a
cyclic projection into $\mathbb{Z}/N_i\mathbb{Z}$ (`P.M41983`, lines 118–124). The proof uses the ratio $\rho=\lambda/\lambda_{\rm lo}$ with
$\lambda_{\rm lo}=\lambda(1-\eta/4)$ and $\eta=t^{-2}\le1$.
Thus $\rho\le2$ (`P.M41983`, lines 81–89). The seed supplies a center
and a local approximation with error $\tau=\varepsilon\lambda/t$ outside
an exceptional set. Radial homogeneity scales this error to $\rho\tau$
(lines 167–179). Equivariance is used to construct the local map.
The seed assumptions impose no equality on the norm of the center.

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
$Y=\Theta^j\varepsilon\le X$. For
$L(\eta)=\log((4+\eta)/(4-\eta))$, the input `Admissible.lossDifference`
bounds $n(L(\eta')-L(\eta))$ by $\delta^2/4$. Monotonicity and $j\le n$
give the same bound for $\Delta=j(L(\eta')-L(\eta))$. Nonnegativity of
$L$ enters separately when passing the bound on $nL(\eta')$ to $j$.
The teaching version assumes the distance comparison with the side
conditions $jL(\eta')\le1$ and $j\eta\le1$ (`P.M56764`, lines 76–93).

Feeding these estimates into the squared-distance comparison yields
$D^2 \le \lambda^2(\delta^2/4) + \lambda^2(12X + 9X^2) \le \lambda^2(\tfrac{1}{4} + \tfrac{21}{10000})\delta^2 \le (\tfrac{3}{5}\delta\lambda)^2$,
so $D \le \tfrac{3}{5}\delta\lambda$ (`P.M56764`, lines 94–114). Scaling the lift $u$ by $\lambda^{-1}$ and
applying radial homogeneity with the triangle inequality removes the factor $\lambda$, giving error
$\Theta^j\varepsilon + \tfrac{3}{5}\delta \le \tfrac{61}{100}\delta$ outside a union of exception sets of cost
$18\Theta^j\varepsilon \le \delta/100$ (`P.M56764`, lines 115–134).

Now the two rational bounds matter. A completed column supplies
$u$ with bounds $6F\lambda t^2$ and $3F\lambda^{255}$, where
$F=\Theta^j$ (`P.M78262`, lines 48–50). Radial scaling by
$\lambda^{-1}$ divides both bounds by $\lambda$ (`P.M89781`, line 59).
The new first bound $6Ft^2$ can still exceed the desired $t+1$.

`SuccessorRules.refineLift` specializes the refinement theorem
(`P.M50577`, lines 94–98) to $c=1$. Its inputs include an admissible
set of samples and, at every regular argument, the target's even-moment
inequalities, norm at most one, and mean zero. The latter are supplied
by `target_conditions`. The preceding estimates ensure exceptional cost
$b<1$ and approximation error $r\le1/2$.

Refinement gives a new lift with first bound $t+1$. It preserves both
$b$ and the second rational bound, and raises the error only to
$r+\lambda^{-1}$. Since $100\le\delta\lambda$, this error is at most
$\delta$. Finally $F\le\lambda$ and $3\le\lambda$ give

$$
\lambda^{-1}(3F\lambda^{255})\le\lambda^{256}.
$$

These are the two bounds in `SelectedLift` (`P.M78262`, lines 111–113,
`P.M56764`, lines 129–143).
