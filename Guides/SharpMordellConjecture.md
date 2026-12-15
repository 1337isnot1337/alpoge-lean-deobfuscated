# Sharp Mordell and the choice of ψ-height

The conclusion is a height inequality on a **curve with a distinguished point and a divisor**. It is uniform over curves of the specified type and number fields of bounded degree. The choice of height matters. The source gives an explicit additive constant for one representative and allows a further bounded correction for other representatives.

The [entry point](../EntryPoints/project-02/SharpMordellConjecture.lean#L102-L119) assembles eight groups of results, listed in `Statements.SharpMordellConjecture 748–783`. This guide traces those groups in project 02 of the Alpöge–Anonymous–Claude source, without a fresh Lean build or independent verification.

## Keep the two marking conventions separate

Let $F$ be a number field of degree $d$. A pair $P=(C,x,\Delta)$ consists of a smooth proper geometrically integral curve of genus $g$, a point $x\in C(F)$, and a finite set of closed points disjoint from $x$. Write

$$
m=\deg\Delta=\sum_{y\in\Delta}[\kappa(y):F],\qquad n=m+1.
$$

The ψ-height statements use $n$, counting the distinguished point as well. Many auxiliary estimates instead use the degree $m$ of $\Delta$ alone. For example, a single quadratic closed point adds two to $m$. The range $2g+n>3$ means $2g+m>2$. The smallest $m$ is three in genus zero, one in genus one, and zero in genus at least two (`Statements.SharpMordellConjecture 251–256`, `Statements.SharpMordellConjecture 268–274` and `Statements.SharpMordellConjecture 332–344`).

Good reduction of the pair at a prime requires a smooth proper model with a closed subscheme étale over the valuation ring cutting out $\{x\}\cup\Delta$ on the generic fiber (`Statements.SharpMordellConjecture 326–329`). The conductor in this file is

$$
\mathcal C(P)=
\frac{\sum_{\mathfrak p\ {\rm bad}}\log N\mathfrak p+\log|\operatorname{disc}F|}{d}.
$$

The assertion `FiniteBad` is unconditional on the numerical range (`Statements.SharpMordellConjecture 616–622`). In genus zero, `P.M44469 7–25` controls the exceptions by a monic separable polynomial's discriminant and the nonzero coefficients. Lines `P.M44469 27–37` combine this with a separate positive-genus reduction result.

## The explicit bound

Write $A_j(s)=\operatorname{ack}(j,s+5)$ and $\epsilon_s=1/(s+1)$. For $2g+m>2$, $d\le r\le s$, $g+m\le s$ and $\epsilon(s+1)\ge1$, the first conjunct of `ExplicitInequalities` is

$$
h_{\rm disc}(P)\le (1+\epsilon)\mathcal C(P)+A_{19}(s),
$$

together with the assertion that $h_{\rm disc}$ is a ψ-height. Equality $\epsilon=\epsilon_s$ is allowed. The proof uses $\mathcal C(P)\ge0$ to increase the slope (`Statements.SharpMordellConjecture 742–750` and `P.M68378 10–14`). For example, over $\mathbb Q$ with $g=0$ and $m=3$, $s=3$ gives slope $5/4$ and constant $\operatorname{ack}(19,8)$.

The second conjunct says that for any `IsHeightOfPsi` representative $h$ there exists a real $c$ such that **simultaneously for all** $s\ge\max(d,g+m)$,

$$
h(P)\le(1+\epsilon_s)\mathcal C(P)+A_{19}(s)+c.
$$

The correction $c$ can depend on the type and on $h$. Both explicit conclusions are assembled in `P.M90027 6–9`. The qualitative `SharpInequality` fixes $g\ge0$, $n,r\ge1$ and $2g+n>3$. For every $\epsilon>0$ and every such $h$ it supplies a constant uniform over fields with $d\le r$ and pairs of that type (`Statements.SharpMordellConjecture 705–707` and `Statements.SharpMordellConjecture 713–715`). The source chooses $t$ with $1/(t+1)<\epsilon$ and then $s=t+r+g+n$ (`P.M51478 54–69`). This does not establish slope one with a fixed additive constant.

## What `discHeight` measures

Here “disc” refers to local expansions and their scales. The field discriminant is a different quantity. The predicate `P.DiscLe H` in `Statements.SharpMordellConjecture 638–642` contains two tests.

* **Polynomial test.** Whenever $F(C)=F(u)$ with $u$ having a pole at $x$, take the monic polynomial generating the vanishing ideal of $\Delta$ in that coordinate. For every splitting over a number field $E$, with roots $\alpha_i$, the projective logarithmic height of the vector $(\alpha_i-\alpha_j)_{i,j}$ must be at most $[E:\mathbb Q]H$ (`Statements.SharpMordellConjecture 27` and `Statements.SharpMordellConjecture 349–350`). In the example $\Delta=\{0,1,\lambda\}$ on the line with $x=\infty$, the vector records $1,\lambda,1-\lambda$, their negatives and zeros.
* **Positive-genus test.** For every expansion $j$ at $x$ and ideal $I$ representing vanishing on $\Delta$, require `DivisorHeightLe` at $dH$ (`Statements.SharpMordellConjecture 294–295` and `Statements.SharpMordellConjecture 346–347`). This uses an extension $E$, distinct evaluations annihilating $I$, and local scale factors. A disc preserves orders and rescales leading coefficients by the scale raised to the order. For **each** pole order from $2g$ through $4g$ inclusive, it must supply a series of that pole order with leading coefficient one, coefficients of absolute value at most one and bounded marked evaluations. The negative sum of the logarithms of the scales, weighted at infinity, is at most $[E:F]dH$ (`Statements.SharpMordellConjecture 178–193`).

The proof first establishes `DiscMordell`, which gives the predicate itself at $H=(1+\epsilon_s)\mathcal C(P)+A_{19}(s)$ whenever $d\le s$ and $g+m\le s$, even without the stability restriction (`Statements.SharpMordellConjecture 653–654`). In `P.M41330 8–27`, the polynomial degree is identified with $m$, the tower formula replaces $[E:F]d$ by $[E:\mathbb Q]$, and the divisor case passes along its local witnesses. The line estimate uses index 16, raised to 19 in `P.M05158 8–12`.

The chosen height is $h_{\rm disc}(P)=\inf\{H:P.\mathrm{DiscLe}(H)\}$ (`Statements.SharpMordellConjecture 727–733`). For $2g+m>2$, the assertion `Least` is an `IsGLB` statement. It does not require membership of the infimum in that set.

## Why the comparisons identify a ψ-height

A split over $E$ lists the pullback of $\Delta$ as distinct $E$-points and lifts $x$. Every such list has length $m$ and, starting from **any** number field extension of $F$, a split exists after a further extension (`Statements.SharpMordellConjecture 542–555` and `Statements.SharpMordellConjecture 578–580`).

A pointed family has nodal charts and a marked closed subscheme étale over the base. A Weil family adds a presentation of a positive power $k$ of the ample logarithmic data (`Statements.SharpMordellConjecture 502–514`, `Statements.SharpMordellConjecture 529–540` and `Statements.SharpMordellConjecture 686–694`). For projective coordinate vectors $a,b$ obtained at the lifted point, the presented value is

$$
w=\frac{\operatorname{logHeight}(a)-\operatorname{logHeight}(b)}
{k[E:\mathbb Q]}.
$$

There are two notions of agreement with these values.

* `IsPsiHeight` asks for **one** presentation with the finite-moduli property, representing each pair of the required type to within a common constant (`Statements.SharpMordellConjecture 563–565` and `Statements.SharpMordellConjecture 604–614`).
* `IsHeightOfPsi` tests **every** Weil family and allows a separate constant for each, valid for every matching value (`Statements.SharpMordellConjecture 696–703`).

The `Comparisons` group supplies a finite list of families covering all pairs of the type (`Complete`) and a one-sided comparison on overlaps (`Comparable`). Interchanging the families gives the other direction. Choose one presented value for each pair. Bounding both lists of comparison constants over the finite cover proves existence of a ψ-height. Comparing any other candidate with the finitely many chosen families characterizes all ψ-heights as exactly its bounded perturbations (`P.M51478 8–37`). The same two comparisons turn a single-family height into an all-family height (`PsiOfOne`, `P.M51478 71–82`).

There is a second route to a specific representative. For a presented value $w$, the two comparisons in `Statements.SharpMordellConjecture 644–651` give

$$
P.\mathrm{DiscLe}(H)\ \Longrightarrow\ w-c\le H,
\qquad P.\mathrm{DiscLe}(w+c').
$$

Thus $w-c\le h_{\rm disc}(P)\le w+c'$. This proves `DiscIsPsi` (`P.M49916 16–24`). Choosing a family from the finite cover gives both a lower bound and a witness of nonemptiness for `Least` (`P.M86019 12–18`). Applying the lower-bound argument to the explicit predicate gives the upper estimate for the infimum (`P.M49916 26–32`). For arbitrary representatives the two finite lists of constants contribute the extra $c$ (`P.M51478 39–52`).

The `AuxiliaryInequalities` group includes the first comparison, the qualitative inequality for single-family heights, and `PsiFibre`, the existence of a single-family height when $g=0,n=4$ (`Statements.SharpMordellConjecture 624–628`). In `P.M42001 106–131` the proof splits the three other markings, matches the ordered triples to a reference fiber and evaluates the presentation there.

## The remaining quantitative branches

For a finite set $S$ outside which the required reduction holds, put

$$
U_s(B)=(1+\epsilon_s)
\left(\sum_{\mathfrak p\in S}\log N\mathfrak p+\log|\operatorname{disc}F|\right)+B.
$$

This quantity is **unnormalized** (`Statements.SharpMordellConjecture 369–373`). For $S$ equal to the bad primes, `P.M44469 39–44` gives $U_s(B)=d(1+\epsilon_s)\mathcal C(P)+B$.

All rows below have $d\le s$. Here $m$ counts the other markings or roots and $q>0$ is the tensor order. The table unfolds `AckermannBounds` in `Statements.SharpMordellConjecture 667–678`. Its proof in `P.M08516 27–43` separates the line, point and pair estimates and then derives the canonical and split forms.

| Conclusion | Further hypotheses | Bound |
|---|---|---|
| `LineHeightWith` | $m\le s$, polynomial with $m$ roots over $E$ | Difference height divided by $[E:F]$ is at most $U_s(A_{16}(s))$ |
| `DiscHeightAt` | $0<g\le s$, curve good outside $S$ | `HeightLe` at $U_s(A_{19}(s))$ |
| `HeightWith` | Same, after extension to $E$ | `FormsLe` at $q[E:F]U_s(A_{19}(s)+4s)$ |
| `PairHeightAt` | $g>0$, $g+m\le s$ | `DivisorHeightLe` at $U_s(A_{19}(s))$ |
| `PoleHeightAt` | Same, with the markings given by distinct $F$-points | Matching evaluations over $E$ with `PolarFormsLe` at $q[E:F]U_s(A_{19}(s)+4s)$ |
| `CanonicalHeightWith` | $g>0$, $g+m\le s$, both cardinality and degree of $\Delta$ equal $m$ | `CanonicalLe` after base change at $q[E:F]U_s(A_{19}(s)+4s)$ |
| `DivisorFormsAt` | A split over $E$, $g=0$, $2\le m\le s$ | `CanonicalLe` at $q[E:F]U_s(A_{16}(s)+4s)$ |
| `DivisorFormsAt` | A split over $E$, $g>0$, $g+m\le s$ | `CanonicalLe` at $q[E:F]U_s(A_{19}(s)+4s)$ |

The first five predicates appear at `Statements.SharpMordellConjecture 306–310` and `Statements.SharpMordellConjecture 377–393`. The form tests bound weighted sums of logarithms of nonzero local values. At infinity they use a mass integral with exponent $2/q$ and bound one. At finite places they impose integrality or a logarithmic condition and require unit absolute values almost everywhere (`Statements.SharpMordellConjecture 88–105`, `Statements.SharpMordellConjecture 218–228` and `Statements.SharpMordellConjecture 423–449`). The final two rows use `Statements.SharpMordellConjecture 582–583`. In particular the genus-zero split-form result includes $m=2$, outside the range of the main ψ-height theorem.

The `SharpMordellWith` component of `AckermannBounds` also gives the single-family estimate with $A_{19}(s)+c$ (`P.M41330 29–34`). The `Families` group includes the splitting result and `PointedHeight`. For $2g+m>2$, a fixed ample presentation with finite moduli, field-degree limit $r$ and $\epsilon>0$, some $B$ bounds the raw height difference by $k[E:F]$ times the analogue of $U_s(B)$ with $\epsilon_s$ replaced by $\epsilon$ (`Statements.SharpMordellConjecture 567–576`). The latter estimate gives the qualitative single-family result after normalizing (`P.M44469 46–64`).

### The nested bounds and Laurent rings

Write $J(f)(b)=f^{[f^{[99]}(b)]}(b)$ for iteration, and $N_i=J^{[i]}(b\mapsto\operatorname{ack}(4b+21,b+5))$ (`Statements.SharpMordellConjecture 12` and `Statements.SharpMordellConjecture 72–75`). These are separate conclusions from the fixed-index estimates.

* `Comparisons` gives the all-family inequality with $N_{24}(s)+c$, and `ExplicitConstantsForm` gives the disc-height inequality with $N_{24}(s)$ alone, both at slope $1+\epsilon_s$ (`P.M82784 7–10` and `P.M81726 7`).
* `Families` also gives the two split-form rows above with $N_{24}(s)+4s$ in genus zero and $N_{23}(s)+4s$ in positive genus (`Statements.SharpMordellConjecture 592–594`).
* `Rings` proves computability of $N_{22}$ and $N_{23}$. In a smooth Laurent subalgebra the pointed condition counts $g$ gaps among possible pole orders. With the corresponding good reduction, the pointed estimate uses $U_s(N_{22}(s))$ for $0<g\le s$ (`Statements.SharpMordellConjecture 44–64` and `P.M12030 10–16`). For $g>0$, $g+m\le s$, the two estimates with $U_s(N_{23}(s))$ distinguish $m$ distinct evaluations from a nonzero radical ideal of quotient dimension $m$. Each has its own reduction condition (`Statements.SharpMordellConjecture 144–163`, `Statements.SharpMordellConjecture 183–203` and `P.M98984 9–15`).

To start at the explicit inequality, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 with the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-02 P.M90027
python3 scripts/inventory.py --read . project-02 P.M90027 | cat -n | sed -n '6,9p'
```
