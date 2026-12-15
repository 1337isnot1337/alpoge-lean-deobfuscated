# Prime Parameter Bounds for the Lift Family

The numerical estimates in Alpöge–Anonymous–Claude (MIT Project 11, `P.M30647`,
lines 9–110) show that any integer (in particular, any prime) $p$ in the dyadic
interval $[J^{10}, 2J^{10}]$ simultaneously satisfies the entropy, step-width,
radius, logarithmic, and power bounds required by the lift construction. The
argument works because the parameters $(n, a, t, \lambda, J)$ are arranged in a
strictly separated hierarchy (`P.M30647`, lines 40–47): for integers $n, a \ge 1$,
$$11n + 4 \le t, \qquad t^2 \le \lambda, \qquad 768\lambda^2 \le J, \qquad \log J \le t,$$
together with a base budget $B \ge (2J^{10})^{n+3} J^{20}$. Every estimate is
purely numerical; primality enters only to guarantee that $[J^{10}, 2J^{10}]$
contains a prime.

## Scale Separation and the Prime Floor

The hierarchy forces $t \ge 4$, $\lambda \ge t^2 \ge 16 \ge 2$, and
$J \ge 768\lambda^2 \ge 3072 \ge 8$. Because $J \ge 1$, the lower endpoint of
the prime interval satisfies $J \le J^{10} \le p$, immediately giving $p \ge 7$
and the direct scale bound $768\lambda^2 \le p$ (`P.M30647`, lines 10–15).

## Why the Constant $768$ Controls the Entropy Term

The core analytic estimate is the entropy bound (`P.M30647`, lines 17–35):
$$16\lambda \sqrt{H(2J^{-3}) + 2J^{-3}\cdot J} \le 1,$$
where $H(q) = -q\log q - (1-q)\log(1-q)$ is the natural binary entropy. On
$q \in [0, 1/64]$, applying the tangent inequality $\log y \le y - 1$ to
$y = (4\sqrt{q})^{-1}$ and $y = (1 - q)^{-1}$ yields
$-q\log q \le 2q + \tfrac{1}{2}\sqrt{q}$ and $-(1 - q)\log(1 - q) \le q$, so
$H(q) \le 3q + \tfrac{1}{2}\sqrt{q} \le \sqrt{q}$. At $q = 2J^{-3}$, the bound
$J \ge 8$ places $q \le 1/256 \le 1/64$, while $2J^{-1} \le 1$ gives
$\sqrt{2J^{-3}} \le J^{-1}$ and $2J^{-3}\cdot J = 2J^{-2} \le J^{-1}$. Hence
$H(2J^{-3}) + 2J^{-2} \le 2J^{-1} \le 3J^{-1}$, and squaring reduces the target
inequality to $(16\lambda)^2(3J^{-1}) = 768\lambda^2 J^{-1} \le 1$, revealing
why the exact threshold constant $768 = 16^2 \cdot 3$ appears in the scale law.

## Step Widths and Complementary Radii

Set $\varepsilon = t^{-2}$, $A = 8nt^{2a}$, and $\eta = \varepsilon + 2/A$
(`P.M30647`, lines 49–63). From $t \ge 4$ and $n, a \ge 1$ we obtain
$\varepsilon \le 1/16$ and $A \ge 8t^2 \ge 128$, so $2/A \le 1/64$ and
$0 < \varepsilon < \eta \le 5/64 < 1/4$. Since $\eta < 1/4$, the inner and outer
radii $R = \lambda(1 + \eta/2)$ and $\theta = \lambda(2 - \eta/2)$ cancel their
perturbations to satisfy $\theta + R = 3\lambda$ while remaining ordered inside
$[\lambda, 2\lambda]$: $\lambda \le R \le \theta \le 2\lambda$ (`P.M30647`, lines 79–92).

## Logarithmic and Power Budgets

Using $p \le 2J^{10}$, $\log 2 \le 1$, and $\log J \le t$ gives
$\log p \le 1 + 10t$ (`P.M30647`, lines 93–100). Since $t \ge 11n + 4 \ge 1$,
$t^2 \ge (11n + 4)t = 10nt + nt + 4t \ge n(1 + 10t)$, establishing
$n\log p \le t^2$. Finally, because $2J^{10} \ge 1$ and $J \ge 1$, raising
$p \le 2J^{10}$ to the $n$-th power gives
$p^n \le (2J^{10})^n \le (2J^{10})^{n+3} J^{20} \le B < B + 2$ (`P.M30647`,
lines 102–109), completing the combined parameter package (`P.M30647`, lines 66–110).
