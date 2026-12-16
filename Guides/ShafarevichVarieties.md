# Shafarevich for hypersurfaces and projective varieties

A small equation has different consequences in the two parts of this theorem. For a hypersurface, the equation itself represents the object up to a linear change of coordinates and a scalar. For a general projective variety, the proof bounds a relation among generators of a **function field**. Passing from that information to isomorphism classes requires extra hypotheses.

This guide traces the two parts of `Statements.ShafarevichVarieties 234–241` in project 01 of the Alpöge–Anonymous–Claude source. It is a source walkthrough without a new Lean build or independent verification.

Fix a number field $K$, put $r=[K:\mathbb Q]$, $\Delta=|\operatorname{disc}K|$, and let $S$ be a finite set of finite primes. Both parts use

$$
P_S=\prod_{v\in S}Nv,\qquad C(S)=1+\log P_S+\log\Delta.
$$

Neither the prime sum nor the coefficient height $h(a)=\operatorname{logHeight}_1(a)$ is divided by $r$ (`Statements.ShafarevichVarieties 46–57`). Each occurrence of `Computable G` concerns a function $\mathbb N\to\mathbb N$ in the exponent. A bound on the number of representatives does not by itself supply an algorithm outputting a list of representatives.

## A · One homogeneous form

The [hypersurface entry point](../EntryPoints/project-01/ShafarevichVarietiesA.lean#L28-L47) pairs `Count` and `Szpiro`. Let $F$ be homogeneous of degree $d\ge3$ in $n$ variables and write $\sigma=n+d$. For each $v\notin S$ there must exist $a_v\in K^\times$ and $g_v\in\mathrm{GL}_n(K)$ such that $a_v F(g_vX)$ comes from a smooth integral form over the valuation ring. Smoothness tests every map to a field. A simultaneous zero of the form and all first partials must be the zero vector (`Statements.ShafarevichVarieties 15–19` and `Statements.ShafarevichVarieties 31–34`).

* **Szpiro.** There is a computable $G_{\rm ht}$ such that for each such $F$ there exists **one** pair $a,g$ over $K$ with $h((aF(gX))_\alpha)\le B$ for every coefficient, where $B=(2r)^{G_{\rm ht}(\sigma)}C(S)$.
* **Count.** There is a computable $G_{\rm ct}$ such that for fixed $n,d,K,S$ one can take **one finite set** $T$ before choosing $F$. Every eligible $F$ has some $aF(gX)\in T$, and $\#T\le\exp((2r)^{G_{\rm ct}(\sigma)}C(S))$. Elements of $T$ need not represent distinct orbits or even satisfy the input hypotheses.

The quantifiers are separate in `Statements.ShafarevichVarieties 49–57`. The adapter checks agreement of definitions at `Statements.ShafarevichVarietiesProvedA 4–17`. The two imports in `P.M27131 7–8` come from `P.M03098 101–111` and `P.M03098 129–130`. The useful line in the assembly is `P.M40018 61–63`, where the proof of the height bound becomes an input to counting.

### Local coordinates to global coefficients

Follow `P.M54145 26–63`. One prime outside $S$ suffices to deduce smoothness over $K$. The proof then makes the local changes equal to the identity off a finite auxiliary set by controlling the coefficients, $d^{-1}$ and a nonvanishing polynomial test together with its inverse.

Two estimates are spelled out in `P.M99403 141` and `P.M99403 180–188`. Write $U_c(H)=(2H)^{(2r)^c}$.

1. For matrices $g_v$ equal to the identity almost everywhere, find a global $\gamma$ and positive integer $b\le U_{c_g}(\Delta)$ so that $g_v^{-1}\gamma$ and $b\gamma^{-1}g_v$ have integral entries at every $v$. Apply this once in size $n$ and once in size one to the scalars, obtaining a second integer $b'$.
2. The resulting form has a smooth integral model in these coordinates wherever $M=bb'P_S$ is a unit. The second estimate supplies a further linear change. The transformed form has algebraic integer coefficients, bounded at every complex embedding by $U_{c_m}(M\Delta)$ (`P.M05916 32–33`, `P.M82975 15` and `P.M82975 26–27`).

The scalar approximation gives $\alpha$ and the matrix approximation gives $\gamma$.
[`P.M54145 64–89`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L70-L95)
applies the second estimate to $\alpha F(\gamma X)$ at $M=bb'P_S$.
At every valuation ring where $M$ is a unit, all three factors are units,
so the proof transfers good reduction to these coordinates. If the additional
change is $h$, the final pair is $\alpha,\gamma h$.

### How the height exponent absorbs the two integers

Put $X=P_S\Delta$ and evaluate $c_g,c_m$ at $\sigma=n+d$. Since $P_S\ge1$
and $\Delta\ge1$, monotonicity gives $b,b'\le U_{c_g}(X)$.
The product rule $U_k(X)U_{k'}(X)\le U_{k+k'+1}(X)$ is used twice in
[`P.M54145 8–24`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L14-L30).
First $bb'\le U_{2c_g+1}(X)$. Then $X\le U_0(X)$ gives

$$
M\Delta=bb'X\le U_{2c_g+2}(X).
$$

Since $r\ge1$ and $b,b'$ are positive integers, the composition estimate
for $U_{c_m}$ applies at $M\Delta\ge1$. It gives
$U_{c_m}(M\Delta)\le H$ for $H=U_{2c_m+2c_g+3}(X)$.
The logarithmic estimate contributes one more to the exponent, so

$$
r\log H\le (2r)^{2c_m+2c_g+4}(1+\log P_S+\log\Delta).
$$

Thus [`P.M54145 28–30`](../Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean#L34-L36)
takes $G_{\rm ht}(\sigma)=2c_m+2c_g+4$. Integrality and the bound at every complex
embedding give height at most $B=(2r)^{G_{\rm ht}(\sigma)}C(S)$ for each coefficient.

### Counting the resulting forms

[`P.M72386 28–42`](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L33-L47)
checks $B\ge1$ and chooses a finite set $T_0\subseteq K$ before choosing $F$.
It contains every element of height at most $B$ and has at most $\exp(16r^2 B)$
elements (`P.M99403 190–191` and `P.M53166 7–15`).

A polynomial of total degree at most $d$ is determined by its coefficients
indexed by $\{0,\ldots,d\}^n$. For example, for a ternary cubic the proof
uses $4^3=64$ slots even though only ten degree-three monomials occur.
[`P.M72386 6–25`](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L11-L30)
uses this injection to form a single set $T$ of polynomials with coefficients
in $T_0$. Homogeneity ensures $aF(gX)$ has total degree at most $d$. The
coefficient bounds therefore place this transform in $T$, with

$$
\#T\le(\#T_0)^{(d+1)^n}\le\exp\!\left(16r^2(d+1)^n B\right).
$$

Since $r\ge1$, we have $d+1\le(2r)^d$ and $16r^2\le(2r)^4$.
Now $nd\le(n+d)^2$ gives $16r^2(d+1)^n\le(2r)^{\sigma^2+4}$.
Substituting $B$ explains the counting exponent in `form_count_bound`,

$$
G_{\rm ct}(\sigma)=\sigma^2+4+G_{\rm ht}(\sigma).
$$

### What Lean counts in the ternary cubic example

<!-- passage-translation:start -->
The [`box` lemma](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L11-L23)
(project-01 `P.M72386 6–18`) calls the coefficient set `T` and the
polynomial set `U`. These are $T_0$ and $T$ above. The map into the
coefficient box sends $P$ to the table $\beta\mapsto P_\beta$ indexed
by $\beta:\mathrm{Fin}\,n\to\mathrm{Fin}\,(d+1)$.

For $n=d=3$, compare two entries that must vanish.

* $(2,2,0)$ has a slot in the table, but its total degree is four.
  This illustrates why many tables in the box cannot represent a cubic.
* $(4,0,0)$ has no slot. If its coefficient were nonzero, the degree in
  the first variable would be at least four, contradicting total degree
  at most three.

The second argument works for every missing slot (lines 13–15).
Together with equality on the recorded slots (line 12), it proves
injectivity. Lines 16–18 use this to make the **set of polynomials**
finite and bound its cardinality by that of the table space.

[The assembly](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L33-L47)
(`w042367`, `P.M72386 28–42`) chooses both sets at lines 35–36.
Only then does line 37 introduce $F$ and use its height bound to choose
$a,g$. The [`hom` lemma](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L28-L30)
(lines 23–25) gives the required degree bound because each variable
is replaced by a homogeneous linear form.

For the [exponent comparison](../Edition/P/Hypersurfaces/B/BoxCountingForForms.lean#L24-L27)
(`v952775`, lines 19–22), put $\sigma=n+d$. Lean enlarges the exponent
twice, first from $d$ to $\sigma$, then from $n$ to $\sigma$.

$$
d+1\le(2r)^d\le(2r)^\sigma
\quad\Longrightarrow\quad
(d+1)^n\le\big((2r)^\sigma\big)^n\le(2r)^{\sigma^2}.
$$

The factor $16r^2$ costs at most four more powers of $2r$.
Lines 38–42 use `Real.exp_nat_mul` to move the table size exponent inside
the exponential and `pow_add` to combine this estimate with the power
already in $B$. Line 30 gets computability by adding the primitive
recursive function $\sigma\mapsto\sigma^2+4$ to $G_{\rm ht}$.
<!-- passage-translation:end -->

## B · A homogeneous ideal

Here $N$ counts the variables, $n$ is the projective dimension and $d$ controls the degrees of equations generating the ideal after saturation. The [second entry point](../EntryPoints/project-01/ShafarevichVarietiesB.lean#L94-L122) preserves **one computable function** $G$ for three conclusions. Put

$$
\sigma=N+d,\qquad \kappa=(2r)^{G(\sigma)}.
$$

There is no $d\ge3$ restriction in this part. For fixed $N,n,d,K,S$ the three conclusions in `Statements.ShafarevichVarieties 218–228` are as follows. All require `GoodOutside`.

1. **Bounded relation for each general $I$.** There exist a number field extension $L/K$ with $[L:\mathbb Q]\le\kappa$, a function field $R$ for $I_L$ and $n+1$ elements $t_i$ generating $R$ as a field over $L$. There is a nonzero polynomial $\chi\in K[T_0,\ldots,T_n]$ with $\chi(t)=0$, total degree at most $\kappa$ and every coefficient of height at most $\kappa C(S)$. The polynomial is over $K$ even though the generators live over $L$. Irreducibility of $\chi$ is not required.
2. **Birational representatives over $K$.** One finite set of ideals covers all general $I$ up to `Birational K` and has cardinality at most $\exp(\kappa C(S))$.
3. **Isomorphism representatives over $K$.** Another finite set, with the same bound, covers all `IsRigid` ideals up to `Isomorphic`.

### What qualifies

Saturation means that for each coordinate $X_i$ some power $X_i^e$ carries the tested polynomial into the ideal. `IsSmooth` requires a prime saturated ideal with no nonzero linear form after every map of the coefficients to a field, and a tangent space of dimension $n+1$ at every nonzero point of the affine cone. `GoodOutside` permits a different matrix at each $v\notin S$. It tests the tangent-space condition on the contraction of the transformed ideal to the valuation ring (`Statements.ShafarevichVarieties 96–102`, `Statements.ShafarevichVarieties 116–121` and `Statements.ShafarevichVarieties 155–162`).

`IsGeneral` adds generation up to saturation by the degree-$d$ part and a general-type condition for every function field presentation (`Statements.ShafarevichVarieties 164–166`). The field is generated by ratios of homogeneous coordinates, and homogeneous equations must cut out exactly the indicated relations (`Statements.ShafarevichVarieties 135–141`). For general type the field must be finitely generated. There must be a transcendence basis $z_i$, dual derivations $D_i$, an integer $m>0$ and a nonzero $a$ such that $a$ and all $az_i$ are regular in the following sense. At each discrete valuation ring containing $K$, each tested element must be expressible as an integral multiple of $\det(D_i u_j)^m$ for some integral $u_j$ (`Statements.ShafarevichVarieties 74–80`).

### Why the relation suffices for geometric counting

The assembly in `P.M07814 14–34` and `P.M99734 48–65` first produces the bounded relation. A coordinate change gives a bounded family of equations and an exceptional integer of the form $aP_S$ (`P.M04462 142–146`). Over $\mathbb C$, the data in `P.M04462 48–53` describe rational functions $t_i=A_i(x)/A_*(x)$ on a chart. They satisfy $\chi(t)=0$ and $x_i f_j(t)=x_j f_i(t)$. A nonvanishing witness keeps the chart and the inverse coordinates meaningful. These identities explain why the $t_i$ can recover the original coordinate ratios.

`P.M97356 46–57` obtains auxiliary parameters and applies a height estimate. `P.M94002 18–37` and `P.M94002 40–52` transport the identities to a finite extension and bound its degree and the coefficients. `P.M38467 11–38` returns to the original ideal and absorbs $\log(aP_S)$ into the conductor bound.

A relation alone need not specify a single irreducible component. The important refinement at `P.M91868 11–18` is that after extending to $\overline K$ the kernel of evaluation at $t$ is a **minimal prime** of $(\chi)$. For a degree bound $c$ there are at most $c$ such primes for each nonzero polynomial. `P.M66235 13–22` counts them over a finite coefficient set. In `P.M66235 35–47` and `P.M66235 58–69` the proof chooses representatives by these primes. Equal kernels and field generation identify the function fields over $\overline K$. If $n+1>N$, the proof uses the empty list.

### Descending the count to $K$

A geometric class can contain several $K$-birational classes. Inside a fixed geometric field $R/\overline K$, the proof considers the subfields $W$ generated over $K$ by the coordinate ratios. Write $A=\#\operatorname{Aut}_{\overline K}(R)$ and let $c$ be the computable bound on $A$ from `P.M99734 31–33` and `P.M11675 11–17`.

Take $M=AP_S$. A finite list $\mathcal L$ covers the intermediate fields in $\overline K$ of degree at most $c$ satisfying the inertia condition outside $M$. In the source this means their elements are fixed by every automorphism acting trivially on residues at a valuation ring containing $M^{-1}$ (`P.M89221 10–13`). The bound is

$$
\#\mathcal L\le (2M\Delta)^{(2r)^{4(c!+4)}}
$$

by `P.M99734 39–42` and `P.M89228 4–7`. Under the descent hypotheses, including agreement of lifts of inertia fixing the respective subfields, the number of possible $W$ is at most $\#\mathcal L\,c^c$ (`P.M04462 166–172`). `P.M92906 34–61` applies this estimate, chooses representatives and recovers function fields over $K$. The finite union over geometric classes multiplies the two bounds (`P.M41436 30–48`). The proof uses $P_S\Delta\le\exp C(S)$ to put the result in the stated form (`P.M41436 7–15` and `P.M92906 13–30`).

### When birational representatives give isomorphism representatives

`IsRigid` is a specific disjunction here. A canonically polarised variety has a generating family of regular pluricanonical coefficients presenting the same model. The other branch requires $n=2$ and a minimal surface, defined by `IsGeneral` in dimension two together with the generation condition. The latter compares valuation sizes of the generating family with powers of Jacobian determinants on local functions (`Statements.ShafarevichVarieties 187–190` and `Statements.ShafarevichVarieties 197–206`).

For two presentations in a common field, `SameModel` requires equality of the local function sets at **every** valuation ring containing $K$ (`Statements.ShafarevichVarieties 180–185` and `Statements.ShafarevichVarieties 194–195`). `P.M68290 78–96` establishes one inclusion by splitting into the two rigidity cases, then exchanges the models to get equality. The selection lemma at `P.M68290 58–60` allows representatives to be chosen from the rigid objects themselves without increasing the list size. This makes the two-sided argument applicable.

Finally `P.M07013 10–30` adds the exponents for the bounded relation and birational count to obtain one $G$ valid for all three results. `P.M78656 18` passes it to `Statements.ShafarevichVarietiesProvedB 24–42` and `Statements.ShafarevichVarietiesProvedB 44–61`, where the public smoothness predicates are matched and both finite sets are retained.

For the two counting arguments, locate part 2 of the [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-01 P.M72386
python3 scripts/inventory.py --copies project-01 P.M92906
python3 scripts/inventory.py --read . project-01 P.M92906 | cat -n | sed -n '34,61p'
```
