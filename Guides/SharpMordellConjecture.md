# Sharp Mordell and the choice of ψ-height

The conclusion is a height inequality on a **curve with a distinguished point and a divisor**. It is uniform over curves of the specified type and number fields of bounded degree. The choice of height matters. The source gives an explicit additive constant for one representative and allows a further bounded correction for other representatives.

The [entry point](../EntryPoints/project-02/SharpMordellConjecture.lean#L81-L98) assembles eight groups of results, listed in `Statements.SharpMordellConjecture 748–783`. This guide traces those groups in project 02 of the Alpöge–Anonymous–Claude source, without a fresh Lean build or independent verification.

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

The `Comparisons` group supplies a finite list of families covering all pairs of the type (`Complete`) and a one-sided comparison on overlaps (`Comparable`) (`Statements.SharpMordellConjecture 755–757`). The proofs below use the project's copies of the definitions. Read side by side, they have the same text as `Statements.SharpMordellConjecture 578–580, 604–614, 686–703, 709–711, 717` up to the coded names; this comparison is the guide's own, not a Lean step. The two sides are different types. Conversion maps such as [`toProofCurvePair`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L93-L94), [`toProofWeilFamily`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L123-L124) and [`toProofPairFunction`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L129-L130) (`w050390`, `w811971` and `w791031`, `Statements.SharpMordellConjectureDefinitions 88–89, 118–119, 124–125`) send a public pair, Weil family or height function to a proof-side one, and `toStatement…` maps go back. Lean relates the public notions and their copies by implications across these maps, not by equality. For example, [`is_height_of_psi_up`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L147-L152) (`w695714`, `Statements.SharpMordellConjectureDefinitions 142–147`) concludes `IsFamilyHeight γ n (toProofPairFunction h)` from `IsHeightOfPsi γ n h`. The same file proves each public group equivalent to the conjunction of the copies of its members with [`comparisons_iff_imported`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L523-L526), [`sharpInequality_iff_imported`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L519-L521) and [`families_iff_imported`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L545-L549) (`w047254`, `w919388` and `w258880`, `Statements.SharpMordellConjectureDefinitions 518–521, 514–516, 540–544`). The entry file only [applies `and_congr`](../EntryPoints/project-02/SharpMordellConjecture.lean#L72-L79) to these and the other five group equivalences.

* `Complete`, copied as [`Complete2`](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L23-L24) (`v875870`, `P.M82969 17–18`). For $g,m$ with $2<2g+m$ there are $N$ and [Weil families](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L13-L21) (`WeilFamily2`, `w903946`, `P.M82969 7–15`; converted by `toProofWeilFamily` and [`toStatementWeilFamily`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L126-L127), `w811971` and `w797216`, `Statements.SharpMordellConjectureDefinitions 118–119, 121–122`) $\Phi_0,\dots,\Phi_{N-1}$, chosen before the field, such that over any number field $F$ every pair of genus $g$ and degree $m$ has, for some $i$, a value $w$ [presented](../Edition/P/Curves/P/PointedCurveHeightConjectures.lean#L15-L20) (`PointedFamily2.HasHeight2`, `w945100.w749004`, `P.M55608 9–14`; related to `HasHeight` by [`pointed_sections_up`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L135-L139) and [`pointed_sections_down`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L141-L145), `w797334` and `w060669`, `Statements.SharpMordellConjectureDefinitions 130–134, 136–140`) by $\Phi_i$ with a split into $m$ points.
* `Comparable`, copied as [`Comparable2`](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L36-L38) (`v497744`, `P.M82969 30–32`). For any two Weil families $\Phi,\Phi'$ and $2<2g+m$ there is a real $c$, chosen before the field, with $w\le w'+c$ over any number field $F$ whenever the pair has genus $g$, $w$ is presented by $\Phi$ and $w'$ by $\Phi'$, both with splits into $m$ points. Interchanging the families gives the other direction. Since the statement holds for every ordered pair of families, it also applies to $(\Phi',\Phi)$ and gives its own constant $c''$ with $w'\le w+c''$ for the same values.
* `SplittingProperties`, copied as [`SplittingProperties2`](../Edition/P/Curves/M/MarkedNodalFamiliesAndHeightInputs.lean#L61-L63) (`w665982`, `P.M70414 56–58`), part of `Families` (`Statements.SharpMordellConjecture 777`). Its first part says that a split of $P$ into $n$ points has $n=\deg\Delta$.

[`uniform_comparison_of_complete_family`](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L16-L42) (`w984395`, `P.M51478 11–37`) takes these three inputs and proves `PsiExists`, copied as [`PsiExists2`](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L29-L30) (`w738975`, `P.M82969 23–24`). For $1\le n$ and $3<2\gamma+n$, some $h$ satisfies `IsHeightOfPsi`, copied as [`IsFamilyHeight`](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L26-L27) (`w467316`, `P.M82969 20–21`; related by `is_height_of_psi_up` and [`is_height_of_psi_down`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L154-L159), `w695714` and `w503010`, `Statements.SharpMordellConjectureDefinitions 142–147, 149–154`), and an $h'$ satisfies it exactly when one constant bounds $|h'(P)-h(P)|$ for all pairs of genus $\gamma$ and degree $n-1$ over all number fields. The source applies it to its proofs of the three inputs as [`importedPsiExists`](../Edition/P/Arithmetic/S/StagedHypothesisAssembly.lean#L161) (`w074223`, `P.M11767 155`).

1. **Choose one presented value for each pair.** [Lines 19–20](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L19-L20) (`P.M51478 14–15`) apply `Complete` with $g=\gamma$ and $m=n-1$. Its condition $2<2\gamma+(n-1)$ is discharged by `by omega`: with $1\le n$, $2\gamma+(n-1)=2\gamma+n-1>2$ because $3<2\gamma+n$. For each pair of genus $\gamma$ and degree $n-1$, `choose!` gives an index $i(P)$ and a value $w(P)$ presented by $\Phi_{i(P)}$ with a split into $n-1$ points. The two are not symmetric. The index keeps the genus and degree proofs as arguments, written `i F P gen e` ([lines 34–35](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L34-L35), `P.M51478 29–30`), and so does the presentation fact `hw F P gen e`. The value `w` takes the field and the pair alone, and [line 25](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L25) (`P.M51478 20`) uses it as the candidate `fun F _ _ P => w F P`. So $h=w$ is defined on every pair, and its values on pairs outside genus $\gamma$ and degree $n-1$ are left unspecified by the proof and never used.
2. **The degree comes from the presentation.** [`deg`](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L21-L24) (`P.M51478 16–19`) says that if any Weil family presents a value at $P$ with a split into $n-1$ points, then $\deg\Delta=n-1$. The presentation contains such a split, and the first part of `SplittingProperties`, read through `.1`, identifies its length with $\deg\Delta$. The proof never reads the second part, the existence of splits. The theorem still takes all of `SplittingProperties` as a hypothesis, and `importedPsiExists` supplies it whole. The step is needed because `IsHeightOfPsi` gives a pair only with its genus and a presented value, while the value $w(P)$ of step 1 comes with `hw`, which needs the degree.
3. **Bounding both lists of comparison constants over the finite cover proves existence of a ψ-height.** [`main`](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L25-L35) (`P.M51478 20–30`) fixes a Weil family $\Psi$. `Comparable` for $(\Phi_j,\Psi)$ and for $(\Psi,\Phi_j)$ gives, for each $j<N$, constants $c_j$ and $d_j$ with $w_j\le v+c_j$ and $v\le w_j+d_j$. Here $w_j$ and $v$ are values presented by $\Phi_j$ and $\Psi$ at the same pair of genus $\gamma$, with splits into $n-1$ points. [`exists_upper_bound_fin`](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L13-L14) (`w181075`, `P.M51478 8–9`) bounds a family of reals indexed by `Fin N` from above. Its range is a finite set of reals, hence bounded above, and each value lies in the range. This gives $b\ge c_j$ and $b'\ge d_j$ for all $j$. For a pair of genus $\gamma$ and a value $v$ presented by $\Psi$ with a split into $n-1$ points, step 2 gives degree $n-1$, so $w(P)$ is presented by $\Phi_{i(P)}$. Then $w(P)-v\le c_{i(P)}\le b$ and $v-w(P)\le d_{i(P)}\le b'$, so $|w(P)-v|\le\max(b,b')$. The constant depends on $\Psi$, as `IsHeightOfPsi` allows.
4. **Bounded perturbations.** [Lines 36–42](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L36-L42) (`P.M51478 31–37`) compare any other candidate $h'$ with the finitely many chosen families. This characterizes all ψ-heights as exactly the bounded perturbations of $h$. If $h'$ satisfies `IsHeightOfPsi`, [lines 37–39](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L37-L39) (`P.M51478 32–34`) apply it to each $\Phi_j$ and bound the $N$ constants by one $b$. At a pair of genus $\gamma$ and degree $n-1$, $w(P)$ is presented by $\Phi_{i(P)}$, so $|h'(P)-w(P)|\le b$. These three lines read neither `cmp` nor `split`. The theorem still assumes both; in the converse direction `cmp` is read through `main` ([line 40](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L40), `P.M51478 35`) and `split` through `deg` ([line 42](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L42), `P.M51478 37`). Conversely, if $|h'(P)-w(P)|\le c$ on these pairs, [lines 40–42](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L40-L42) (`P.M51478 35–37`) take the constant $\max(b,b')$ that step 3 gives for a family $\Psi$. With the degree from step 2, the triangle inequality gives $|h'(P)-v|\le c+\max(b,b')$ for every $v$ presented by $\Psi$ with a split into $n-1$ points.

The same two comparisons turn a single-family height into an all-family height. [`presentation_transfer_of_comparable`](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L76-L87) (`w818305`, `P.M51478 71–82`) takes `Comparable` and `SplittingProperties` and proves `PsiOfOne`, copied as [`PsiOfOne2`](../Edition/P/Curves/P/PresentedFamilyHeights.lean#L44) (`w513719`, `P.M82969 38`). For $1\le n$ and $3<2\gamma+n$, every $h$ that satisfies `IsPsiHeight` for $\gamma,n$ satisfies `IsHeightOfPsi` for $\gamma,n$. The source applies it to its proofs of the two inputs as [`importedPsiOfOne`](../Edition/P/Arithmetic/S/StagedHypothesisAssembly.lean#L163) (`w039976`, `P.M11767 157`). Let $h$ satisfy `IsPsiHeight`, copied as [`IsModuliHeight`](../Edition/P/Curves/P/PointedCurveHeightConjectures.lean#L22-L25) (`w847648`, `P.M55608 16–19`; related by [`is_psi_height_up`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L161-L167) and its converse [`torusWordProduct`](../Edition/Statements/SharpMordellConjectureDefinitions.lean#L169-L175), `w403663` and `w383697`, `Statements.SharpMordellConjectureDefinitions 156–162, 164–170`). It supplies a pointed family $\Phi$, natural numbers $\nu,\nu'$, tuples $s$ and $r$ of $\nu$ and $\nu'$ elements of the function field of $\Phi$, a natural number $k$ and a real $c$. They satisfy ampleness of $\Phi$, finite moduli for $n-1$ markings, $0<k$ and the presentation condition for $s,r,k$. Over any number field, every pair of genus $\gamma$ and degree $n-1$ then has a value $w$ presented by $\Phi$ through $s,r,k$ with a split into $n-1$ points and $|h(P)-w|\le c$. The proof never reads the finite-moduli hypothesis: the pattern `-` discards it in [line 77](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L77) (`P.M51478 72`). The statement `PsiOfOne` still assumes it, as part of `IsPsiHeight`. For any Weil family $\Psi$, [lines 78–79](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L78-L79) (`P.M51478 73–74`) package $\Phi$ as a Weil family with the $\nu,\nu',s,r,k$ given by the hypothesis, its ampleness, $0<k$ and the presentation condition. They apply `Comparable` to it and $\Psi$ in both orders at genus $\gamma$ and $n-1$ points, which gives $c_1$ and $c_2$. The condition $2<2\gamma+(n-1)$ of `Comparable` is discharged there by `by omega`, and this is where $1\le n$ and $3<2\gamma+n$ are used: with $1\le n$, $2\gamma+(n-1)=2\gamma+n-1>2$ because $3<2\gamma+n$. At a pair of genus $\gamma$ with a value $v$ presented by $\Psi$ with a split into $n-1$ points, [lines 81–83](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L81-L83) (`P.M51478 76–78`) obtain degree $n-1$ from the first part of `SplittingProperties`, read through `.1` as in step 2. The proof never reads the second part. The theorem still takes all of `SplittingProperties` as a hypothesis, and `importedPsiOfOne` supplies it whole. The hypothesis on $h$ then gives a value $w$ presented by $\Phi$ with $|h(P)-w|\le c$ ([lines 84–85](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L84-L85), `P.M51478 79–80`). Since $w\le v+c_1$ and $v\le w+c_2$, [lines 86–87](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L86-L87) (`P.M51478 81–82`) conclude $|h(P)-v|\le c+\max(c_1,c_2)$, the constant chosen in [line 80](../Edition/P/Curves/U/UniformMordellBoundsFromFiniteFamilies.lean#L80) (`P.M51478 75`).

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
