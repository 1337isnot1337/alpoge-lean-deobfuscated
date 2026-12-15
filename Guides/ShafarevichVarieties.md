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

In `P.M54145 64–89` the proof composes the two matrix changes. The logarithmic estimate in `P.M54145 8–24` absorbs $b,b'$ into the exponent. With $c_g,c_m$ evaluated at $\sigma$, the chosen exponent is $2c_m+2c_g+4$ (`P.M54145 28–30`).

### Counting the resulting forms

For $B\ge1$ a finite set of at most $\exp(16r^2 B)$ elements of $K$ contains every element with $h\le B$ (`P.M99403 190–191` and `P.M53166 7–15`). A polynomial of total degree at most $d$ is determined by the coefficients indexed by $\{0,\ldots,d\}^n$. This overcounts harmlessly. For example, for a ternary cubic the proof uses $4^3=64$ slots even though only ten degree-three monomials occur.

The resulting bound is $\exp(16r^2(d+1)^n B)$. Since $16r^2(d+1)^n\le(2r)^{\sigma^2+4}$, the code takes

$$
G_{\rm ct}(\sigma)=G_{\rm ht}(\sigma)+\sigma^2+4
$$

in `P.M72386 6–25` and `P.M72386 28–42`.

### How the height and counting exponents are assembled

In `P.M54145 64–89` the second estimate is applied at $M=bb'P_S$. The integers $b$ and $b'$ are already in hand from the approximations in sizes $n$ and one, and $P_S>0$.

It returns a further linear change $h$ and bounds the coefficients after this second change by $U_{c_m}(M\Delta)$ at every complex embedding, for $c_m$ evaluated at $\sigma=n+d$.

The composed pair is therefore $\alpha$, the scalar from the size one approximation, and $\gamma h$, the product of the first change with the second. `P.M54145 64–89` also proves good reduction outside $S$ for the form in the $\gamma$ coordinates, which is the input at $M$.

Absorbing $b$ and $b'$ is `P.M54145 8–24`. Its hypotheses are $b,b'\le U_{c_g}(\Delta)$, with $c_g$ evaluated at $\sigma$, and $P_S\ge1$ and $\Delta\ge1$.

Monotonicity in the size argument gives $b,b'\le U_{c_g}(P_S\Delta)$. The product rule for $U$ bounds a product of an index $k$ bound and an index $k'$ bound, at the same size, by an index $k+k'+1$ bound.

Hence $bb'\le U_{c_g+c_g+1}(P_S\Delta)$. One further multiplication by $P_S\Delta$, using $P_S\Delta\le U_0(P_S\Delta)$, gives $M\Delta=bb'P_S\Delta\le U_{c_g+c_g+1+0+1}(P_S\Delta)$.

The proof chooses $H=U_{c_m(1+1)+(c_g+c_g+1+0+1)+1}(P_S\Delta)$ and shows $U_{c_m}(M\Delta)\le H$. The first summand in the index, $c_m(1+1)$, is the cost at level $c_m$ of replacing the size $P_S\Delta$ by $M\Delta$.

The logarithmic estimate for $U$ contributes one further index step. The resulting exponent is the index of $H$ plus one: $c_m(1+1)+(c_g+c_g+1+0+1)+1+1=c_m+c_m+(c_g+c_g)+4$.

It gives $r\log H\le(2r)^{c_m+c_m+(c_g+c_g)+4}(1+\log P_S+\log\Delta)$. The passage to $C(S)$ is the rewrite by `discriminantBound5` at the end of `P.M54145 64–89`, and the code takes

$$
G_{\rm ht}(\sigma)=c_m+c_m+(c_g+c_g)+4
$$

in `P.M54145 28–30`, with $B=(2r)^{G_{\rm ht}(\sigma)}C(S)$.

Counting starts from this $B$. In `P.M72386 28–42` the set $T$ of elements of $K$ of height at most $B$ is obtained before $F$ is chosen, and the code checks $B\ge1$.

The box step in `P.M72386 6–25` gives one finite set $U$ with $\#U\le(\#T)^{(d+1)^n}$. It contains every polynomial of total degree at most $d$ with all coefficients in $T$, by injection into the coefficients indexed by $\{0,\ldots,d\}^n$.

A Szpiro transform $aF(gX)$ lies in $U$. Homogeneity gives total degree at most $d$, as in `P.M72386 6–25`, and the height bound $B$ puts every coefficient in $T$, as used in `P.M72386 28–42`.

Hence $\#U\le\exp(16r^2(d+1)^nB)$, using $\#T\le\exp(16r^2B)$ in `P.M72386 28–42`. The remaining numerical step in `P.M72386 6–25` is

$$
16r^2(d+1)^n\le(2r)^{\sigma^2+4}
$$

for $r>0$: the proof splits the right hand side as $(2r)^{\sigma^2}(2r)^4$, bounds $(d+1)^n$ by the first factor and $16r^2$ by the second, and concludes by monotonicity of $\exp$.

Therefore $\#U\le\exp((2r)^{\sigma^2+4}B)=\exp((2r)^{G_{\rm ht}(\sigma)+\sigma^2+4}C(S))$. The code takes $G_{\rm ct}(\sigma)=G_{\rm ht}(\sigma)+\sigma^2+4$ in `P.M72386 28–42`.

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
