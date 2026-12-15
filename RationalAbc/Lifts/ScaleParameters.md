# Scale parameters in the lift construction

The [lift family](../../Integration/Lifts.lean) is constructed by induction on the size up to $2J$.
The [fourteen inequalities](ScaleParameters.lean) isolate the arithmetic used in this induction.
The construction of the lifts still uses project 11. In particular, the estimates here only
supply the numerical part of P.M74233 and P.M19989.

## How far apart must the scales be?

The error parameter $t$, the summand budget $λ$ and the size parameter $J$ satisfy
$10^6 ≤ t ≤ λ ≤ J$. These inequalities alone would allow $λ=t$. The extra assumption
$t^a ≤ λ$ with $a ≥ 20$ gives $t^{20} ≤ λ$. See P.M54950 lines 88–94 and
P.M74233 lines 8–24. A prime $p ≥ J^{10}$ is at least $7$ and at least $2J$.
The [width estimate](ScaleParameters.lean#L130) gives $η>0$ and $η^2<1/4$ for $η=t^{-2}$.

## Why choose a half-integer decay exponent?

Write $d(t)=t^{-5}/\sqrt{t}$ as in P.M54950 line 27.
For $t ≥ 1$ the bounds $1 ≤ \sqrt{t} ≤ t$ give
$t^{-6} ≤ d(t) ≤ t^{-5}$. The [two bounds](ScaleParameters.lean#L40)
let us absorb a small term $8δ ≤ t^{-6}$ and use $t^{-5} ≤ 1/16$ once $t ≥ 16$.
This is how P.M19989 lines 11–19 and 67–74 use the decay factor.

For example, $3t^{-8}=(3t^{-2})t^{-6} ≤ d(t)$, so $3(d(t)+t^{-8}) ≤ 4d(t)$.
This [numerical comparison](ScaleParameters.lean#L87) explains the available margin.
In the full argument the normalized estimate has coefficient $3$, the intermediate
bound uses $7/2$ and the size induction uses $4$ (P.M54950 lines 78–81, 125–135).

## How many summands fit?

Project 11 takes two summands of weight one and $k=⌈t^7⌉$ of weight one half.
Their total weight is $W=2+k/2$ (P.M54950 lines 21–23).
For $t ≥ 4$ we have $k+2<t^7+3 ≤ t^8 ≤ t^{20} ≤ λ$.
The [count bound](ScaleParameters.lean#L189) handles the same ceiling as P.M19989 lines 47–55.

* **Uniform error.** Dividing by $W$ costs at most a factor of two since $1 ≤ (k+2)/W ≤ 2$.
* **Single error.** From $W ≥ t^7/2$ we get $1/W ≤ 2t^{-7}$. The other normalization
  divides $3λ/t$ by $⌈λ⌉$ to obtain at most $3/t$ (P.M54950 lines 39–41 and 51–52).
* **Quadratic budget.** The bound $2λ ≤ J$ gives $λJ ≤ J^2/2$, and $J ≥ 2$ gives
  $J ≤ J^2/2$. P.M19989 lines 37 and 85–88 use the factor-of-two estimate directly.
  The [last lemma](ScaleParameters.lean#L299) also derives it from $λ ≥ 2$ and $λ^{21} ≤ J$.
