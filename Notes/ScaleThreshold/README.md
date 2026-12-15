# How large must J be to dominate powers of log J?

Write $t=\log J$. We need $t\ge R$ and $t^a\le J$ for every integer
$0\le a\le K$. The [archive](../../Edition/P/ExplicitBounds/E/ExplicitLargeScaleThreshold.lean#L20-L54)
takes $J\ge 3^{K^2+R}$. For positive integers $K,R$, a strictly smaller
integer cutoff works.

$$
J\ge\max\{3^R,\ K^{2K}\}.
$$

For example, take $K=4$ and $R=1$. The old cutoff is $3^{17}=129140163$.
The new one is $4^8=65536$. These are illustrative inputs to the general
inequality. The parameters in the application are much larger.

## Split the exponential in half

For $K>0$ put $s=t/K$. The two factors of $t=Ks$ can each be bounded by
$\exp(s/2)$.

* The condition $J\ge K^{2K}$ gives $t\ge2K\log K$, so $K\le\exp(s/2)$.
* The inequality $1+u\le\exp u$ at $u=s/2-1$ gives
  $s\le 2\exp(s/2-1)\le\exp(s/2)$.

Thus $t\le\exp s$. Raising to the power $K$ gives $t^K\le\exp t=J$.
Since $J\ge3^R$, we also have $t\ge R\ge1$, so all smaller powers work.

The second bullet applied to $K$ gives $2K\log K\le K^2$. This recovers
the old power lemma and gives $K^{2K}\le\exp(K^2)\le3^{K^2}$. Both
terms in the maximum are therefore strictly below $3^{K^2+R}$.
See [Power.lean](Power.lean) for the analytic step, including $K=0$,
and [Proof.lean](Proof.lean) for the cutoff.

## Which powers does the archive need?

In [Scale.lean](Scale.lean), write $B=\max(n,10,M)$,
$b=17\cdot1755^n+B+5$, $p=1729\cdot2^n$ and
$C=\max(bp,10((n+4)10+21))$. The exponent splits as follows.

$$
K=C+10(b+30)+bp,\qquad
R=10^6(B+1)^3+C+11n+20+10^{30}.
$$

The three powers have exponents $bp$, $C$ and $10(b+30)$.
Each is at most $K$. The other conditions use $t\ge R$. For instance,
if $c_0\le M$, then $c_0\le B\le10^6(B+1)^3\le t\le t^2$.

The [project 01 construction](../../Edition/P/Arithmetic/A/AssemblyOfLimitAndFrobeniusEstimates.lean#L13-L25)
uses the cubic and $bp$ estimates to build frame lifts, then uses the
other bounds to construct limit data. In project 11 the
[rational abc argument](../../RationalAbc/Growth.lean#L14-L32) uses
the same $B$ but a different growth function. The improvement here
concerns the numerical hypotheses for the scale construction.

## One bound for all n up to m

Set $M=2000$ and $A=2^n$. Since $1755\le2^{11}$ and $n<A$, we have
$b\le2^{11}A^{11}$ and $p\le2^{11}A$. Substituting gives
$K\le2^{12n+24}$ and $R\le2^{12n+101}$.
The [archive comparison](../../Edition/P/Arithmetic/E/ExplicitScaleThresholdComparison.lean#L43-L75)
squares its bound on $K$, giving the intermediate exponent $24n+111$
before rounding up to $100000m+100000$.

For the new cutoff, $3^R\le 2^{2R}$ handles the first term. For the
second, write $d=12n+24$. Then $K^{2K}\le2^{2dK}$, and
$2d\le2^{n+6}$ gives $2dK\le2^{13n+30}$. Both terms fit below
$2^{2^{13m+102}}$ whenever $n\le m$.
[Uniform.lean](Uniform.lean) proves this suffices for all the numerical
conditions. It leaves the downstream constructions unchanged.

## Source and replay

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
Line numbers in the table refer to the restored sources.

| Step | Project 11 | Project 01 |
| --- | --- | --- |
| Power lemma | [`P.M65090` 12–22](../../Edition/P/ExplicitBounds/E/ExponentialPowerBounds.lean#L17-L27) | [`P.M32469` 15–29](../../Edition/P/Arithmetic/L/LogarithmicGrowthFromScaleThreshold.lean#L20-L34) |
| Six scale conditions | [`P.M23956` 12–18](../../Edition/P/ExplicitBounds/E/ExplicitScaleAndFrameErrorData.lean#L17-L23) | [`P.M75260` 9–15](../../Edition/P/Arithmetic/P/PlainLimitDataAndScaleGrowth.lean#L14-L20) |
| Parameters and threshold | `P.M69332` 6–23 | [`P.M70776` 66–77](../../Edition/P/Arithmetic/L/LimitEstimatesAndPrimeSystemRequirements.lean#L82-L95) |
| Scale theorem | `P.M69332` 25–65, `w725102` | [`P.M32469` 39–86, `w866749`](../../Edition/P/Arithmetic/L/LogarithmicGrowthFromScaleThreshold.lean#L44-L91) |

[Check.lean](Check.lean) imports the project 11 power lemma and recovers
its exact type. For the scale theorems, it recovers the original
threshold with the numerical conclusions collected in `Bounds`.
The two archive records use different names for the same fields.
The replay checks axioms and direct proof dependencies. It does not
build the frame constructions.

```sh
lake env python3 scripts/check_examples.py Notes/ScaleThreshold
```
