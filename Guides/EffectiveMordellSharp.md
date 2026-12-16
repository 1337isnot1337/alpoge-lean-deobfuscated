# Effective Mordell Sharp and the four height estimates

There are **four conclusions in two projects**. Project 03 proves `Special` for two classes of equations. Project 06 proves `AllDegrees`, with separate estimates for ordinary points and $S$-integral points. The two copies of `Statements.EffectiveMordellSharp` are byte-identical. Lines `Statements.EffectiveMordellSharp 115–122` define `Statement` as the conjunction of the two pairs. The reading edition exposes a separate proof for each pair.

This guide traces the Alpöge–Anonymous–Claude source. It does not report a fresh Lean check or independent verification. In both projects write $d=[K:\mathbb Q]$, $D_K=|\operatorname{disc}K|$ and $h(z)=\mathrm{logHeight}_1(z)/d$ (`Statements.EffectiveMordellSharp 14`). The source references in each section belong to the project in its heading.

## Project 03 · Special

The [first entry point](../EntryPoints/project-03/EffectiveMordellSharpA.lean#L28-L38) pairs two results from `P.M73700`. Both use a **sum** of absolute logarithmic heights of nonzero coefficients, denoted here by $A$. This is `hP` or `hU` in `Statements.EffectiveMordellSharp 34–36`. Define

$$
B(b,A)=(15bd)^{2\cdot10^8d}(1+A+\log D_K)
      +(15bd)^{4\cdot10^{15}d}.
$$

| Case | Hypotheses | Conclusion |
|---|---|---|
| Smooth plane | $G$ homogeneous in three variables of degree $N\ge4$, smooth as below, $G(P)=0$, $P_i\ne0$ | $h(P_j/P_i)\le B(N,A)$ for every $j$ |
| Superelliptic | $s^N=f(t)$ with $s,t\in K$, $f$ squarefree of degree $m$, and the numerical conditions below | $h(t)\le B(m+1,A)$ |

In `Statements.EffectiveMordellSharp 22–26` smoothness asks that some partial derivative be nonzero at **every** nonzero vector over the algebraic closure. The superelliptic conditions are $N\ge2$ and the existence of a natural number $a$ with $a(N-1)\ge3$ and $m=aN$ or $m+1=aN$. For instance, $N=2$ admits degrees five and six with $a=3$. The superelliptic conclusion bounds the input $t$ alone (`Statements.EffectiveMordellSharp 73–83`).

### Why these two equations can share an estimate

The common input in `P.M40876 13–32` is a polynomial $F(U,V,Z)$, monic of degree $N$ in $Z$, irreducible over the algebraic closure, with the coefficient of $Z^i$ homogeneous of degree $a(N-i)$. Take norms in the algebra obtained by adjoining a root in $Z$. The two polynomials whose norms matter are

$$
F_Z,\qquad \alpha F_U+\beta F_V+\lambda F_Z,
$$

where $\lambda$ is homogeneous of degree $a-1$ in $U,V$. Every common divisor $H_0$ of the norms must satisfy

$$
\deg H_0 + 2N < aN(N-1).
$$

Both special cases arrange $\deg H_0=0$, so the strict inequality reduces to $2<a(N-1)$. This explains both numerical cutoffs.

**Smooth case.** Pick $u,v\in\{0,\ldots,N\}$ with $G(u,1,v)\ne0$ (`P.M35957 29–30`). The substitution in `P.M00464 9–14` is

$$
F(U,V,Z)=G(U+uZ,Z,V+vZ)/G(u,1,v).
$$

It makes the polynomial monic with $a=1$. The argument at `P.M63173 17–38` selects $0\le r\le2N^3$ with $(\alpha,\beta,\lambda)=(1,r,r^2)$. It uses smoothness to rule out a common divisor of positive degree. With $c=100(N+1)^6$, the reduction in `P.M95515 45–64` and `P.M95515 86–97` supplies the alternatives stated in `P.M60174 14–20`. Either the ratio height is at most $c(1+A)$, or there is a solution $F(1,t,s)=0$ giving the bound $c(1+A+h(t))$. Thus the argument does not need every original point to lie in a single affine chart.

**Superelliptic case.** Homogenize $f$ to degree $aN$ and order the variables so that $f^{\mathrm{hom}}(1,t)=f(t)$. Set $F=Z^N-f^{\mathrm{hom}}(U,V)$ (`P.M75171 10–13`). Choose $0\le r\le m$ with $f(r)\ne0$ and take $(\alpha,\beta,\lambda)=(1,r,0)$ (`P.M02763 9–10` and `P.M02763 27–36`). The degree-zero common-divisor lemma `P.M84093 137–140` uses squarefreeness and the restriction to the two possible degrees. Substitution gives the transformed solution with the original $s,t$. The coefficient cost is bounded by $(m+2)(1+A)$ (`P.M60174 7–12` and `P.M02763 37–51`).

**Arithmetic input.** With $Y=15aNd$ and $\Sigma$ the sum of heights of the transformed coefficients and auxiliary data, `P.M92723 8–9` and `P.M97649 7–11` give

$$
h(t)\le Y^{16\cdot10^7d}(1+\Sigma+\log D_K)+Y^{31\cdot10^{14}d}.
$$

In `P.M73700 38–62` a putative violation leads to a prime and $d$ maps into Witt vectors, with vanishing on the combined coordinates. The prescribed product of the maps is the norm (`P.M56484 132–138`). The local construction provides a contradictory nonvanishing witness. The explicit powers are obtained at `P.M73700 83–105`. For superelliptic equations $aN\le m+1$ and the coefficient cost contributes one power of the final base (`P.M73700 117–140`). In the smooth case $c\le(15Nd)^6$ pays for both the coefficient and ratio comparisons (`P.M73700 142–171`).

#### From $16\cdot10^7d$ to $2\cdot10^8d$

[`WeightedHeightLinearDegreeExponents`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatementsPart3.lean#L14-L15) (`v406768`, `P.M92723 8–9`) is the displayed bound above. In [`WeightedParameterHeightBound`](../Edition/P/Arithmetic/E/ExplicitCurveHeightStatements.lean#L12-L17) (`w371349`, `P.M97649 7–11`) the quantity $\Sigma$ is the sum

$$
S=\textstyle\sum h(\text{coefficients of }G\in K[U,V][Z])+h(\alpha)+h(\beta)+\sum h(\text{coefficients of }\lambda),
$$

so the bound reads $T\le M(1+S+L)+B$ with $T=h(t)$, $L=\log D_K$, $M=Y^e$, $B=Y^g$, $e=16\cdot10^7d$ and $g=31\cdot10^{14}d$. Both final statements are obtained from it by one real inequality, [`transfer`](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L113-L121) (`P.M73700 107–115`). Its hypotheses are $X\ge2$, $H,L,M\ge0$, $M\le X^e$, $B\le X^g$ and

$$
S\le X^k(1+H),\qquad T\le M(1+S+L)+B,\qquad h\le X^k(1+H+T).
$$

It concludes $h\le X^{e'}(1+H+L)+X^{g'}$ whenever $e+2k+2\le e'$ and $g+k\le g'$. Here $H$ is the coefficient sum $A$ of the original equation, $X$ is the final base, $e'=2\cdot10^8d$ and $g'=4\cdot10^{15}d$. The first inequality is the cost of the change of model and the third returns from the transformed solution to the original quantity $h$.

Put $T_0=T-B$ and $h_0=h-X^kB$. Now $T_0\le M(1+S+L)$ and $h_0\le X^k(1+H+T_0)$, so we can apply the version without the additive term, [`EffectiveMordell3.transfer`](../Edition/P/Arithmetic/E/EffectiveMordellHeightTransferPart2.lean#L104-L122) (`P.M34002 99–117`). Put $\Lambda=1+H+L$. Since $X\ge2$, every power of $X$ is at least 1, and

$$
1+S+L\le2X^k\Lambda,\qquad T_0\le2X^{e+k}\Lambda,\qquad 1+H\le X^{e+k}\Lambda.
$$

Adding the last two gives $1+H+T_0\le3X^{e+k}\Lambda\le X^{e+k+2}\Lambda$, because $X^2\ge4$. Thus

$$
h_0\le X^k(1+H+T_0)\le X^{e+2k+2}\Lambda\le X^{e'}\Lambda.
$$

Finally $X^kB\le X^{g+k}\le X^{g'}$, so adding this term back gives $h=h_0+X^kB\le X^{e'}\Lambda+X^{g'}$. The main exponent pays $k$ twice, once for the coefficient cost and once for the return to $h$, and pays $2$ for the constant $3$. The constant term pays $k$ once.

| | [Superelliptic](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L123-L146) (`P.M73700 117–140`) | [Smooth plane](../Edition/P/Arithmetic/E/ExplicitCurveHeightProofsPart2.lean#L148-L177) (`P.M73700 142–171`) |
|---|---|---|
| $X$ | $15(m+1)d$ | $15Nd$ |
| $Y\le X$, so $M\le X^e$, $B\le X^g$ | $aN\le m+1$, from $m=aN$ or $m+1=aN$ | $a=1$, so $Y=X$ |
| coefficient cost | $S\le(m+2)(1+A)$ and $m+2\le X$ | $S\le100(N+1)^6(1+A)$ and $100(N+1)^6\le X^6$ |
| $h$ | $h(t)\le X(1+A+h(t))$, the same $t$ | $h(P_j/P_i)\le100(N+1)^6(1+A+h(t))$ |
| $k$ | $1$ | $6$ |
| main exponent | $16\cdot10^7d+4\le2\cdot10^8d$ | $16\cdot10^7d+14\le2\cdot10^8d$ |
| constant exponent | $31\cdot10^{14}d+1\le4\cdot10^{15}d$ | $31\cdot10^{14}d+6\le4\cdot10^{15}d$ |

The coefficient costs are [`SuperellipticHeightReduction`](../Edition/P/Arithmetic/S/SuperellipticHeightReductionStatements.lean#L13-L19) with $c_S(N,m)=m+2$ and [`SmoothPlaneCurveHeightReduction`](../Edition/P/Arithmetic/S/SuperellipticHeightReductionStatements.lean#L21-L29) with $100(N+1)^6$ (`P.M60174 7–20`). In the smooth case $X\ge15N$ as $d\ge1$, and $N\ge4$ gives $15N\ge10(N+1)$, so $N+1\le X/10$ and $100(N+1)^6\le X^6/10^4$. The other smooth alternative, $h(P_j/P_i)\le100(N+1)^6(1+A)$, needs only $X^6\le X^{2\cdot10^8d}$. The gaps $e'-e=4\cdot10^7d$ and $g'-g=9\cdot10^{14}d$ are at least $4\cdot10^7$ and $9\cdot10^{14}$, far more than the $2k+2\le14$ and $k\le6$ the transfer uses.

## Project 06 · AllDegrees

The [second entry point](../EntryPoints/project-06/EffectiveMordellSharpB.lean#L27-L38) uses a different dependence on the field. For a bivariate $G\in K[X,Y]$ of total degree at most $\delta$, take $H$ bounding **each** coefficient height and choose an embedding into $\overline{\mathbb Q}$. Define

$$
T_K=\frac{\log D_K}{d}+(1+\log d)^{2^{55}},\qquad
L_S=\frac{1}{d}\sum_{\mathfrak p\in S}\log\operatorname{Norm}(\mathfrak p).
$$

Both conclusions hold for every coordinate of $P\in K^2$ satisfying $G(P)=0$ (`Statements.EffectiveMordellSharp 100–111`).

* **Mordell** gives $h(P_j)\le\delta^{2^{420}}(H+T_K)$ under `HasLargeHeight`. This is the irreducible function-field model with genus at least two from `Statements.EffectiveMordellSharp 53–66`. See [Effective Mordell](EffectiveMordell.md) for the interpretation of genus.
* **Siegel** gives $h(P_j)\le\delta^{2^{420}}(H+L_S+T_K)$. Here $S$ is a finite set of nonzero prime ideals of $\mathcal O_K$ and both coordinates must be integral outside $S$. The irreducible function-field model has genus $g$ and $n$ distinct places where either generator $x$ or $y$ has a pole (`Statements.EffectiveMordellSharp 90–93`). It requires $2g+n>2$. Thus a genus-zero model needs at least three such places, a genus-one model at least one. A pole shared by both functions counts once.

The distinction from project 03 is especially visible in the exponent of $\delta$. It is fixed as $K$ varies. This does not imply that the resulting numerical bound is smaller for every fixed equation and field.

### One vanishing rule for both proofs

The two assembly steps `P.M48073 6` and `P.M83497 8` both supply `w302021`. This is the uniform estimate `w091420` in `P.M65108 7–8`, proved at `P.M89969 56–59`. For $k\ge5$ there is a natural number $B\le k^{2^{406}}$ that works over every number field once the real parameter $J$ satisfies $J\ge B T_K$.

<!-- passage-translation:start -->
#### Where the exponent 406 comes from

The [uniform rule](../Edition/P/Arithmetic/U/UniformWittVanishingStatement.lean#L12-L18)
chooses $B$ **before** the number field $K$ and the real parameter $J$.
In project 06, [`w302021`](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L61-L64)
takes `w589510 2 5 k` for $B$ and discharges two different obligations.

**The size of $B$.** Write $U(z)=2^{2^z}$. Then $U(z+1)=U(z)^2$.
[The proof](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L45-L59)
uses this identity twice.

1. For $k\ge2$, take the least natural $z$ with $k\le U(z)$.
   If $z=0$, then $U(z)=2\le k^2$. Otherwise $U(z-1)<k$, so
   $U(z)<k^2$. This is `v607117` (`P.M89969:40–46`).
2. [The growth lemma](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L17-L43)
   `w810823` (lines 12–38) requires a starting index of at least 20
   and adds 385. Apply it at $z+20$, using $k\le U(z)\le U(z+20)$.
   This gives $B\le U(z+405)$.
3. Now use the upper bound on $U(z)$ in `w713612` (lines 48–54).

$$
B\le U(z+405)=U(z)^{2^{405}}\le(k^2)^{2^{405}}=k^{2^{406}}.
$$

The 20 and 385 come from the growth estimate. The final increment
comes from squaring $k$.

**The height threshold.** The field factor `w093581 K` is
[exactly $T_K$](../Edition/P/Arithmetic/E/ExplicitPlaneCurveHeightStatements.lean#L12-L13).
The comparison in `P.M65108:10–13` bounds the smaller expression
$1+\log d+(\log D_K)/d$ by $T_K$. In the final application
(`P.M89969:56–59`), [`w469889`](../Edition/P/Arithmetic/W/WittVanishingTowerEstimate.lean#L15)
bounds the required exponent at level two by $2^{55}$. Since
$1+\log d\ge1$, replacing the exponent by $2^{55}$ can only increase
the required height. Thus $J\ge B T_K$ suffices for the
[nonzero vanishing rule](../Edition/P/NumberFields/N/NumberFieldWittVanishingReductions.lean#L37-L46)
with index sets of sizes five and two.
<!-- passage-translation:end -->

The rule applies to five integral coordinates and two polynomial relations, subject to degree, size and norm bounds. Given also a controlled nonzero $M\in\mathcal O_K$, it produces a prime $p>k$ and **one** map $\sigma:\mathcal O_K\to W_p$ into the Witt vector ring used by the proof. The image of $M$ is a unit, and a specified space of polynomials vanishes at the mapped coordinates (`P.M47063 10–15` and `P.M47063 23–38`). Both proofs use a local construction at that same map to obtain a polynomial in the space with nonzero value. Compare `P.M76642 67–77` with `P.M24416 79–96`.

### Mordell and the exponent of the degree

The change of model in `P.M40062 93–99` uses $a=28\delta^9$ and $2\le N\le\delta$. With $T_0=1+\log d+(\log D_K)/d\le T_K$ (`P.M57941 7`, `P.M88203 8` and `P.M65108 10–13`), its transformed height cost is at most $(\delta+2)^{210}(H+T_0)$. An original coordinate either satisfies this estimate already or has height at most $(\delta+2)^6(H+1+h(t))$ for a transformed solution.

The height lemma `P.M76642 79–84` multiplies the transformed cost plus $T_K$ by the explicit product in `P.M40062 104–105`. To see how $2^{406}$ from the selection rule enters, put $u=a+N+2$. The degree parameter satisfies $k\le u^8$, and $u\le\delta^{14}$ (`P.M55606 10–28` and `P.M55606 46–54`). For $B\le k^q$ the whole product is bounded by $\delta^{14(59+8q)}$. At $q=2^{406}$ the final transfer uses

$$
14(59+8\cdot 2^{406})+434\le2^{420}.
$$

The two cases and the use of the height lemma are at `P.M55606 99–123`.

### Why Siegel needs only $2g+n>2$

The model in `P.M41258 60–66` chooses $t=x-\kappa y$ with $0\le\kappa\le\delta$ and scales $y$ by a nonzero constant. If $x,y$ are regular at a place, so is $t$. Conversely the monic equation forces the scaled $y$ to be regular wherever $t$ is, and $x=t+\kappa y$ is then regular too. Thus $t$ has exactly $n$ distinct poles (`P.M49836 108–121`). The corresponding arithmetic coordinate $t_0=P_0-\kappa P_1$ is integral outside $S$ (`P.M49836 150–153`).

Let $N$ be the degree of $t$, let $D_\infty$ count its poles with multiplicity, and let $I$ count them once each. The divisor used here is

$$
R=\operatorname{div}(dt)+D_\infty+I,\qquad
\deg R=2g-2+N+n>N.
$$

At a pole of order $e$, the coefficient $-e-1$ of $\operatorname{div}(dt)$ cancels against $e+1$. Over a finite value the coefficient of $R$ is the ramification index minus one. See `P.M60444 47–71` and `P.M60444 87–111`. This calculation accommodates multiple poles. The [plane curve argument](MordellPlaneCurves.md) with simple poles instead obtains a degree greater than $2N$ using $g\ge2$.

For a suitable generator $s$, choose an integer $\ell$ avoiding the negative residues of $ds/dt$ above a finite set containing the finite branch values. This prevents cancellation when taking the norm of $\ell+ds/dt$ (`P.M60444 150–166`). Its denominator must have degree at least $\deg R$, hence greater than $N$ (`P.M60444 270–277` and `P.M04125 23–27`). The corresponding polynomial condition in `P.M79584 26–32` requires $\deg H_0+N<\deg D_0$ for every common divisor of the norms of $F_Z$ and $\ell F_Z-F_T$, where $D_0$ is the first norm. Here $F_T$ differentiates the coefficients of $F$ in $K[T]$ (`P.M67629 10`). The conversion is applied in `P.M49836 136–146`.

To see where $S$ enters the arithmetic argument, read `P.M41258 17–29`. After a shift $0\le j\le d$ ensuring $|\phi(t_0+j)|\ge1/2$ at every complex embedding, the proof writes

$$
t_0+j=x_0/w^{2N},\qquad m_0=u_1x_0+u_2w
$$

with integral entries and $x_0,w,m_0$ nonzero. The size bounds include $L_S$. A fifth coordinate supplies the transformed curve equation. These two relations are the inputs to the vanishing rule (`P.M79584 21–23`, `P.M24416 117–122` and `P.M24416 155–163`). The resulting height estimate is stated in `P.M41258 53–58`. The final transfer in `P.M49836 154–183` uses $2+1000+1000+379+41\cdot2^{406}\le2^{420}$, leaving the $L_S$ term visible in the conclusion.

To follow the divisor argument, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 7 using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-06 P.M60444
python3 scripts/inventory.py --read . project-06 P.M60444 | cat -n | sed -n '87,111p'
```
