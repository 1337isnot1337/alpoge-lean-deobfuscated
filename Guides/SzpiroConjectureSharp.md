# Sharp Szpiro bounds for curves, heights and local indices

Why can the same constant bound a discriminant **plus** an archimedean term? The number-field proof keeps track of the finite-place contribution of 1728. It cancels the cost of passing from $j/1728$ back to $j$ at infinity. Over $\mathbb Q$ the proof adds two other arguments, one integrating over a disk in the complex plane and one counting divisors of the discriminant.

[`Statements.SzpiroConjectureSharp 237–251`](../Edition/Statements/SzpiroConjectureSharp.lean#L237-L251) splits into two named parts. The original statement files in the two Alpöge–Anonymous–Claude projects are byte-identical.

| Project and reading edition | Public part | Original theorem |
| --- | --- | --- |
| [project-01, part F](../EntryPoints/project-01/SzpiroConjectureSharpF.lean#L59-L72) | `OverField` | `w791800.w765667` |
| [project-10, part Q](../EntryPoints/project-10/SzpiroConjectureSharpQ.lean#L129-L143) | `OverRationals` | `w345333.w765667` |

This is a source walkthrough with original line references. It records the definitions used here, without a new build, an independent proof check or a comparison of the height and local index conventions with other normalizations. For the shared Szpiro reductions see [the companion guide](SzpiroConjecture.md).

## Part F in project-01

### Three left sides, one right side

Take a number field $F$ of degree $d$ and a Weierstrass equation with $\Delta\ne0$. Write $j=c_4^3/\Delta$, $h(x)=\operatorname{logHeight}_1(x)/d$ and $L=\log|\operatorname{disc}F|/d$. For a finite place $v$, minimize the discriminant order over models integral there, obtaining $m_v$. The tame exponent $f_v$ is 0 when $m_v=0$. Otherwise it is 1 if a minimizing model has unit $c_4$, and 2 if none does. Put $D=\sum_v m_v\log Nv/d$ and $T=\sum_v f_v\log Nv/d$, where $Nv$ is the absolute ideal norm.

[`Statements.SzpiroConjectureSharp 23`](../Edition/Statements/SzpiroConjectureSharp.lean#L23), [`47–73`](../Edition/Statements/SzpiroConjectureSharp.lean#L47-L73), [`101–102`](../Edition/Statements/SzpiroConjectureSharp.lean#L101-L102), [`112–128`](../Edition/Statements/SzpiroConjectureSharp.lean#L112-L128) bounds each of

$$
D,\qquad h(j),\qquad
H_{\mathrm{naive}}=D+\frac1d\sum_{\sigma:F\to\mathbb C}\log\max(1,|\sigma(j)|)
$$

by

$$
\left(6+\frac1{m+1}\right)(T+L)
+7\cdot 2^{\,2^{((d+3)!)^{160}(36m+42)^2}}+72
$$

for every natural $m$. The last left side uses the infinite part of the height of $j$. Adding the first two inequalities would charge the right side twice. The proof takes a different route.

### Why the constant contains $36m+42$

[`P.M62298 7–12`](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L13-L18), [`19–27`](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L25-L33) first defines $`C_0(d,t)=2^{\,2^{((d+3)!)^{160}(t+2)^2}}`$. Its abc theorem comes through [`P.M84814 57–61`](../Edition/P/Arithmetic/S/SharpFixedDegreeAbcFromComponents.lean#L62-L66). In [`P.M29007 7–10`](../Edition/P/Arithmetic/E/ExplicitRelativeHeightInequality.lean#L12-L15) a relative abc estimate has an error term

$$
C_0(r,t)\left(\frac{\log|\operatorname{disc}k|}{[k:\mathbb Q]}
+(1+\log[k:\mathbb Q])^E\right),\qquad r=[F:k].
$$

[`P.M01979 7–15`](../Edition/P/Arithmetic/E/ExplicitFactorialHeightBound.lean#L13-L21) sets $k=\mathbb Q$. Now $r=d$, the discriminant logarithm vanishes, and the power is 1 for any $E$. This leaves exactly $C_0(d,t)$. The [number-field abc guide](AbcInequalityFields.md) discusses the same specialization in another project.

At $t=36m+40$, $\epsilon=1/(t+1)$ satisfies
$6(1+\epsilon)/(1-5\epsilon)=6+1/(m+1)$. The $t+2$ inside $C_0$ gives $36m+42$. The equation for the function $C$ in the public statement fixes this formula. It does not allow the proof to choose an unspecified constant.

### The first two estimates

[`P.M18111 54–61`](../Edition/P/Consequences/D/DirectCorollaryAssembly.lean#L59-L66) supplies two theorems whose types appear at [`P.M22359 47–49`](../Edition/P/Consequences/E/ExplicitAbcCorollaryDependencies.lean#L53-L55), [`55–58`](../Edition/P/Consequences/E/ExplicitAbcCorollaryDependencies.lean#L61-L64). Both projections of `w664660` are used. Only the first projection of `w566074` is needed for $H_{\mathrm{naive}}$.

Suppose $c_4c_6\ne0$ and put $x=j/1728$, so $x-1=c_6^2/(1728\Delta)$. Let $a_v,b_v$ be the orders of $c_4,c_6$ adjusted to a minimal model. Define

$$
g_v=\min(3a_v,2b_v,m_v+\operatorname{ord}_v1728),\qquad
G=\frac1d\sum_v g_v\log Nv,\qquad H=h(x)+G.
$$

[`P.M44073 172–210`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L178-L216) gives the local formulas and the inequalities used in the reduction. Write $R(x)$ for the sum of $\log Nv/d$ over places where $x$ or $x-1$ is a nonunit. If $A,B$ are the normalized sums of $a_v,b_v$, then

$$
G+R(x)\le A+B+T+4\log6,\qquad 3A\le H,\qquad 2B\le H+\log2.
$$

Apply abc in the form $h(x)\le(1+\epsilon)(R(x)+L)+C_0(d,t)$ ([`P.M24050 10–12`](../Edition/P/AdditionalResults/U/UniformNumberFieldAbcStatements.lean#L15-L17) and [`P.M71087 21–25`](../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L26-L30)). [`P.M14037 516–538`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L521-L543) obtains

$$
\max(D,h(j)-\log1728)\le H,\qquad
\frac{1-5\epsilon}{6}H\le(1+\epsilon)(T+L+8)+C_0(d,t).
$$

[`P.M14037 495–515`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L500-L520) handles $j=0$ or $1728$ separately. [`P.M20432 37–75`](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L42-L80) bounds the maximum with additive term $7C_0(d,t)+56$ and uses $\log1728<8$ to restore the full height within the common allowance $7C_0(d,t)+72$.

### How the proof pays for the archimedean sum

The extra estimate is $H_{\mathrm{naive}}\le H$ ([`P.M22568 164–167`](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L170-L173)). Read [`P.M73883 229–262`](../Edition/P/Consequences/D/DiscriminantAndArchimedeanJHeight.lean#L234-L267), [`263–316`](../Edition/P/Consequences/D/DiscriminantAndArchimedeanJHeight.lean#L268-L321) in two pieces.

1. At infinity, group embeddings by their infinite place $w$, with multiplicity $n_w$. The relation $j=1728x$ gives
   $$
   \sum_\sigma\log\max(1,|\sigma(j)|)
   \le\sum_w n_w\log^+|x|_w+d\log1728.
   $$
2. At a finite place the source proves
   $$
   m_v+\operatorname{ord}_v1728\le
   \max(0,-\operatorname{ord}_v x)+g_v.
   $$
   Multiply by $\log Nv$ and sum. The extra term on the left sums to $d\log1728$. The proof establishes finite support before distributing the sums.

The $d\log1728$ terms cancel. The remaining positive logarithms combine into `logHeight₁ x`, giving the desired comparison after division by $d$.

### Where the multiplicity enters

<!-- passage-translation:start -->
For a complex embedding $\sigma:F\to\mathbb C$, let $w$ be its infinite
place. The [grouping lemma](../Edition/P/Consequences/D/DiscriminantAndArchimedeanJHeight.lean#L234-L243)
(`w247412`, project-01 `P.M73883 229–238`) works for any function
$f:\mathbb R\to\mathbb R$. All embeddings above $w$ give the same
value $f(w(y))$ because $|\sigma(y)|=w(y)$. The rewrite
`Finset.univ.sum_fiberwise` groups these terms. Then
`InfinitePlace.card_filter_mk_eq` counts how many there are. For instance,
a nonreal embedding and its conjugate give two copies of $f(w(y))$.

[The bound](../Edition/P/Consequences/D/DiscriminantAndArchimedeanJHeight.lean#L245-L266)
(`w326737`, `P.M73883 240–261`) uses the lemma **backwards** at line 244.
It expands the weighted sum for $x=j/1728$ so that both sides can be
compared at the same embedding. For $t\ge0$ write
$\log^+t=\log\max(1,t)$. Lines 247–255 give

$$
\log\max(1,|\sigma(j)|)
=\log^+(1728|\sigma(x)|)
\le \log 1728+\log^+|\sigma(x)|.
$$

The inequality is `Real.posLog_mul`. For $0<|\sigma(x)|<1$ it can be
strict, since the truncation discards the negative contribution from
$\log|\sigma(x)|$. Each embedding contributes one copy of the constant.
Thus `Embeddings.card` at line 259 gives $d\log 1728$.

In [the final comparison](../Edition/P/Consequences/D/DiscriminantAndArchimedeanJHeight.lean#L299-L321)
(`w472937`, `P.M73883 294–316`), `hfin` contains the weighted finite
orders of $1728$ on the left. The identity `h1728` makes their sum
exactly the constant on the right of the archimedean bound. After
rewriting the height as a sum over places, `linarith` cancels the two.
<!-- passage-translation:end -->

[`P.M05588 19–24`](../Edition/P/Consequences/A/AbcCurveCorollaryAssembly.lean#L25-L30), [`66–68`](../Edition/P/Consequences/A/AbcCurveCorollaryAssembly.lean#L72-L74) and [`P.M74488 35–38`](../Edition/P/Consequences/A/AbcFaltingsEquivalenceAssembly.lean#L41-L44) supply this comparison to [`P.M09662 321–368`](../Edition/P/Consequences/G/GlobalRadicalAndCommonOrderEstimate.lean#L326-L373). The argument gives

$$
\frac{1-5\epsilon}{6}H_{\mathrm{naive}}
\le (1+\epsilon)(T+9+L)+C_0(d,t).
$$

If $c_4c_6=0$, [`P.M09662 369–396`](../Edition/P/Consequences/G/GlobalRadicalAndCommonOrderEstimate.lean#L374-L401) instead uses $D\le5T+12\log6$ and bounds each archimedean summand by $\log1728$. [`P.M68303 26–63`](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L31-L68), [`98–115`](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L103-L120) includes the field discriminant in the abc error and clears denominators to obtain the stated bound. [`Statements.SzpiroConjectureSharpProvedF 8–34`](../Edition/Statements/SzpiroConjectureSharpProvedF.lean#L15-L41) identifies the public predicates with the internal ones and transfers the triple.

## Part Q in project-10

For a globally minimal integral equation with $\Delta\ne0$, let $N$ be the product of prime powers using the infimum over Tate-form candidates $f+\operatorname{componentCount}(\kappa)=v_p(\Delta_U)+1$. See [`Statements.SzpiroConjectureSharp 39–41`](../Edition/Statements/SzpiroConjectureSharp.lean#L39-L41), [`136–201`](../Edition/Statements/SzpiroConjectureSharp.lean#L136-L201). With $n\in\mathbb N$ put

$$
\epsilon=\frac1{n+6},\qquad K=\operatorname{tower}(3,12(n+5)+90),\qquad
B=6\left(K(36N)^{1+\epsilon}\right)^{1/(2(1-5\epsilon))}.
$$

The tower iterates $u\mapsto2^u$ three times. [`Statements.SzpiroConjectureSharp 211–212`](../Edition/Statements/SzpiroConjectureSharp.lean#L211-L212), [`242–247`](../Edition/Statements/SzpiroConjectureSharp.lean#L242-L247) fixes $B$ and requires three conclusions. [`P.M04824 9–10`](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L15-L16), [`15–25`](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L21-L31) supplies integer abc at index $n+5$ and invokes the argument at [`P.M75345 63–97`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L68-L102) via [`P.M56423 9–11`](../Edition/P/Consequences/C/CombinedAndSecondaryBoundAssembly.lean#L15-L17).

The first conclusion is $\max(|c_4|^3,c_6^2,1728|\Delta|)\le B^{12}$. The [companion guide](SzpiroConjecture.md) follows the extraction of $u^4,u^6$ from the invariants and the abc estimate for the resulting cube minus square. The intermediate conductor is $T_W=\prod_{p\mid\Delta}p^{1+\mathbf1_{p\mid c_4}}$. [`P.M93117 61–71`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L66-L76) supplies $T_W\mid N$ with $N>0$, allowing monotonicity in the conductor.

### Why a disk gives the second conclusion

[`Statements.SzpiroConjectureSharp 89–95`](../Edition/Statements/SzpiroConjectureSharp.lean#L89-L95) defines

$$
f(x)=4x^3+b_2x^2+2b_4x+b_6,\qquad
\mathcal A=2\int_{\mathbb C}|f(x)|^{-1}\,dx,\qquad
h_{\mathrm{int}}=-\tfrac12\log\mathcal A.
$$

This is `faltingsHeightInt` on the given equation. [`P.M45237 96–116`](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L102-L122) uses three distinct roots. The integrable majorant has translated, truncated inverse distances near the roots and a tail $16(1+|x|)^{-3}$.

Let $S=\max(|c_4|^3,c_6^2)>0$ and $R=S^{1/6}$. [`P.M21472 10–48`](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L15-L53), [`50–96`](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L55-L101) shifts the cubic to

$$
f(u-b_2/12)=4u^3-(c_4/12)u-c_6/216.
$$

On $|u|<R$ we have $|c_4|\le R^2$ and $|c_6|\le R^3$, hence $|f|\le5R^3$. The zeros have measure zero. Integrating the lower bound for the reciprocal over this disk gives $\mathcal A\ge2\pi/(5R)\ge S^{-1/6}$. Consequently

$$
h_{\mathrm{int}}\le \frac1{12}\log S\le\log B.
$$

[`P.M74234 58–60`](../Edition/P/Consequences/M/MainCurveTheoremsPart2.lean#L64-L66) and [`P.M16585 28–77`](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L33-L82) assemble this estimate first with $T_W$. [`P.M75345 21–30`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L26-L35), [`51–61`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L56-L66), [`63–69`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L68-L74), [`77–79`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L82-L84) rewrites the logarithm and enlarges the conductor to $N$.

### Why a divisor count gives the third conclusion

[`Statements.SzpiroConjectureSharp 221–232`](../Edition/Statements/SzpiroConjectureSharp.lean#L221-L232) uses an explicit set of nonsingular points. An affine point is excluded when $|x|_p\le1$ and both indicated partial derivatives have norm less than one. Let $i_p$ be the index of the additive subgroup generated by the included points. `tamagawaProduct` is the product of these indices.

The [reduction `tamagawaDivisorReduction`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L100-L102) (`w951654`, `P.M47790 94–96`) takes five inputs in this order. They are hypotheses of this step. In the last four, $p$ is a prime and $W$ an equation over $\mathbb Z_p$.

1. [`TateNormalFormExists`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L64-L66) (`w861041`, `P.M47790 58–60`). For an integral globally minimal $W$ with $\Delta\ne0$ and every prime $p$, some change of variables $C$ over $\mathbb Z_p$ with $u=1$ puts $W$ over $\mathbb Z_p$ in the [Tate form](../Edition/P/Consequences/L/LocalReductionTypesAndConductor.lean#L58-L69) of a Kodaira symbol $\kappa$.
2. [`AdditiveDiscValuationBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L68-L71) (`w696498`, `P.M47790 62–65`). If $\Delta\ne0$ and $W$ is in the Tate form of a symbol $\kappa$ different from every $\mathrm I_n$, then $p\mid c_4$ and $\operatorname{componentCount}(\kappa)+1\le v(\Delta)\le\operatorname{componentCount}(\kappa)+1+v_p(1728)$. Here $v(\Delta)$ is the valuation of $\Delta$ in $\mathbb Z_p$ and $v_p(1728)$ the $p$-adic valuation of the integer 1728.
3. [`TamagawaIndexInvariant`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L77-L79) (`w118949`, `P.M47790 71–73`). Every change of variables over $\mathbb Z_p$ leaves $i_p$ unchanged.
4. [`AdditiveTamagawaBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L88-L90) (`w910917`, `P.M47790 82–84`). Under the hypotheses of the second input, $1\le i_p\le\min(4,\operatorname{componentCount}(\kappa))$.
5. [`MultiplicativeTamagawaBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L94-L96) (`w026289`, `P.M47790 88–90`). If $W$ is in the Tate form of $\mathrm I_n$, then $1\le i_p\le\max(n,1)$. Here $n=0$ is allowed. The input does not assume $\Delta\ne0$, but the Tate form of $\mathrm I_n$ includes $p^{n+1}\nmid\Delta$, which forces it.

The conclusion is [`TamagawaDivisorBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L43-L47) (`w093067`, `P.M47790 37–41`). The source proves the five inputs as `w661081`, `w975168`, `w831795`, `w705368` and `w807861` ([`P.M64755 56`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L62), [`58–65`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L64-L71), [`79–81`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L85-L87), [`96–97`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L102-L103), [`105–106`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L111-L112)) and [applies the reduction to them](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L114-L116) at `P.M64755 108–110` (`w174176`). The [third chain below](#part-q-project-10-third-chain-tate-forms-discriminant-valuations-and-tamagawa-bounds) traces the proofs of all five inputs and of the conductor-11 Tamagawa product.

**The local bound.** [`local_index_bounds`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L22-L45) (`w622346`, `P.M19923 17–40`) fixes an integral globally minimal $W$ with $\Delta\ne0$ and a prime $p$. Global minimality is used only to apply the first input, which gives $C$ with $u=1$ and $\kappa$. A change of variables multiplies the discriminant by $u^{-12}$, so $C\cdot W$ has the same discriminant $\Delta$ over $\mathbb Z_p$. By the third input it also has the same $i_p$. The proof then bounds $i_p$ for $C\cdot W$.

* If $\kappa=\mathrm I_n$, the fifth input gives $1\le i_p\le\max(n,1)$. The Tate form of $\mathrm I_n$ includes $p^n\mid\Delta$ in $\mathbb Z_p$. Since $\Delta\ne0$, this means $n\le v(\Delta)$. [The valuation identity](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L16-L20) (`w093479`, `P.M19923 11–15`) identifies $v(\Delta)$ in $\mathbb Z_p$ with $v_p(\Delta)$ for the integer $\Delta$. Hence $\max(n,1)\le\max(1,v_p(\Delta))$.
* Otherwise the fourth input gives $1\le i_p\le\min(4,\operatorname{componentCount}(\kappa))\le\operatorname{componentCount}(\kappa)$. The lower bound of the second input gives $\operatorname{componentCount}(\kappa)+1\le v_p(\Delta)$, again by the valuation identity. So $i_p<v_p(\Delta)$. The cap 4, the divisibility $p\mid c_4$ and the upper bound on $v(\Delta)$ are not used.

In both cases $1\le i_p\le\max(1,v_p(\Delta))$. For example, $v_p(\Delta)=1$ allows only $\mathrm I_1$. Every component count is at least 1, so the second input excludes the additive symbols. The Tate form of $\mathrm I_n$ requires $p^n\mid\Delta$ and $p^{n+1}\nmid\Delta$, which forces $n=1$ and hence $i_p=1$. With $v_p(\Delta)=5$, type $\mathrm I_5$ gives $i_p\le5$. Another symbol needs $\operatorname{componentCount}(\kappa)\le4$, which leaves only II, III and IV with counts 1, 2 and 3, so $i_p\le3$. If $p\nmid\Delta$, then $\max(1,0)=1$ forces $i_p=1$.

**The product.** The source defines the product as [`∏ᶠ` over all primes](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L38-L41) (`w283458`, `P.M47790 32–35`). In Lean `∏ᶠ` is 1 when infinitely many factors differ from 1. [`global_index_bounds`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L57-L82) (`w740392`, `P.M19923 52–77`) proves the reduction. The local bound is the first part of the conclusion. For the second part, [`localIndexAt` and `localIndexAt_prime`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L47-L55) (`w554729` and `w232135`, `P.M19923 42–50`) give a function on all natural numbers, with value $i_n$ at a prime $n$ and 1 otherwise. The product still ranges over primes, with each factor evaluated at the underlying natural number. A prime outside $\Delta$ has $i_p=1$, so every factor different from 1 comes from a prime dividing $|\Delta|$. Since $\Delta\ne0$, these primes form a finite set, and `∏ᶠ` becomes the ordinary product of [`localIndexAt`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L47-L51) over the prime factors of $|\Delta|$ as natural numbers. This is the form in which the divisor count is written. Finally $\tau(|\Delta|)=\prod_{p\mid\Delta}(v_p(\Delta)+1)$ and $\max(1,v_p(\Delta))\le v_p(\Delta)+1$, so the following comparison holds factor by factor.

$$
\prod_p i_p=\prod_{p\mid\Delta}i_p\le\prod_{p\mid\Delta}\max(1,v_p(\Delta))\le\prod_{p\mid\Delta}(v_p(\Delta)+1)=\tau(|\Delta|),
$$

where $\tau$ counts positive divisors. Take the equation $[0,-1,1,-10,-20]$, with $\Delta=-11^5$. It is globally minimal in the sense of [`ImportedIsGloballyMinimal`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L19-L21). Here is a direct check for this example. Write the scale of a rational change of variables as $u=a/b$ in lowest terms. The new discriminant is $-11^5 b^{12}/a^{12}$. Integrality forces $a^{12}\mid 11^5$, hence $|a|=1$, so its absolute value cannot decrease. Under the five inputs, the local bounds give $\prod_p i_p\le5$, while $\tau(11^5)=6$. The statement [`Conductor11Example`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L104-L106) (`w546309`, `P.M47790 98–100`), a `def … : Prop`, says that the conductor is 11 and the product is 5. The source [proves it](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L118-L120) as `w054341` (`P.M64755 112–114`).

For **every** integer $k\ge1$, [`P.M47223 43–70`](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L49-L76), [`72–104`](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L78-L110) estimates the divisor factor $e+1$ for $p^e$. If $p\ge2^k$, then $e+1\le2^e\le p^{e/k}$. For smaller primes it uses $2k\,p^{e/k}$. There are at most $2^k$ such primes.

Thus [`P.M75345 80–97`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L85-L102) concludes

$$
\prod_p i_p\le (2k)^{2^k}|\Delta|^{1/k}\le (2k)^{2^k}B^{12/k}.
$$

[`Statements.SzpiroConjectureSharpProvedQ 20–39`](../Edition/Statements/SzpiroConjectureSharpProvedQ.lean#L27-L46), [`41–80`](../Edition/Statements/SzpiroConjectureSharpProvedQ.lean#L48-L87), [`82–92`](../Edition/Statements/SzpiroConjectureSharpProvedQ.lean#L89-L99) checks the height and index definitions, matches the two sets of Tate witnesses constructor by constructor and transfers all of `w066376`. The ordinary rational wrapper keeps only its first projection.

## Tracing the four main chains in Lean

This section expands the summaries above. Part F citations are project-01; Part Q citations are project-10.
Each step gives the reading-edition link and the original coded name.

### Part F (project-01): local orders, elimination, and clearing denominators

Fix a number field $F$, a finite place $v$, and $W$ over $F$ with $\Delta\ne0$. Write $\operatorname{ord}_v$ for the integer order
(`projectiveVanishingOrder`, original `w698702`, project-01 [`P.M44073 57`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L63)) and $m_v$ for `minDiscOrd2`
(`w029572`, `P.M44073 65–66`), the least discriminant order among integral models at $v$. The scale uses integer division. Put

$$
s_v=\frac{\operatorname{ord}_v\Delta-m_v}{12},\qquad
a_v=\operatorname{ord}_v c_4-4s_v,\qquad
b_v=\operatorname{ord}_v c_6-6s_v,
$$

$$
g_v=\min\bigl(3a_v,\;2b_v,\;m_v+\operatorname{ord}_v1728\bigr).
$$

These are [`localScaleOrder`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L178-L179), [`adjustedC4Order`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L181-L182), `adjustedC6Order`, `localCommonOrder` (`w914237`, `w033364`,
`w932616`, `w291182`): [definitions](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L178-L188)
(project-01 `P.M44073 172–182`).

Assume $c_4c_6\ne0$ and choose an integral model $W'$ attaining $m_v$. Then
$\operatorname{ord}_v\Delta(W')=m_v$ (upper bound: $W'$ is not [`DivAt2`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L60-L61) at $m_v+1$; lower bound: `Nat.sInf_le`
applied to $W'$), so $a_v,b_v$ are the ordinary orders of $c_4(W'),c_6(W')$, hence $\ge0$:
[model invariant orders nonnegative](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L121-L123)
(`w173766`, project-01 `P.M14037 116–118`). Adding $m_v\ge0$ and $\operatorname{ord}_v1728\ge0$ gives $g_v\ge0$
(`w754844`, `P.M14037 160–167`).

The local input is the proposition [`LocalRadicalOrderBound`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L198-L203) (`w917284`, [`P.M44073 192–197`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L198-L203)):
[statement](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L198-L203). For $x=j/1728$ it says

$$
g_v+\mathbf 1_{v\in R(x)}\le a_v+b_v+f_v+4\operatorname{ord}_v6,
$$

where $R(x)$ is the set of finite places where $x$ or $x-1$ is a nonunit and $f_v$ is [`condExp2`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L75-L78) (`v405730`,
[`P.M44073 69–72`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L75-L78)). In `P.M14037` this, the global comparisons `w309048` ([`P.M44073 201–210`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L207-L216)) and the exceptional
bound `w716368` (`P.M44073 212–214`) are hypotheses; the summation below is proved from them.

Let $S$ be the finite set of places where any of $a_1,a_2,a_3,a_4,a_6,c_4,c_6,\Delta,6$ has nonzero order.
Outside $S$ all of $m_v,f_v,a_v,b_v,g_v$ vanish and $x,x-1$ are units ([`local_data_of_unit_coefficients`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L209-L239)), using
[normalized $j$ formulas](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L174-L191)
(`w670500`, `w403573`, `P.M14037 169–186`): $x=c_4^3/(1728\Delta)$ and $x-1=c_6^2/(1728\Delta)$ from `W.c_relation`.
[Finite support](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L393-L411) (`P.M14037 388–406`)
rewrites each `∑ᶠ` as a sum over $S$ ([`finsum_eq_sum_of_zero_outside`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L331-L336)). Multiplying the local inequality by
$\log Nv\ge0$, summing, and using $\sum_v\operatorname{ord}_v6\log Nv=d\log6$ (the norm of $6$) gives
[`radical_add_common_order_le`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L382-L437) (`w920922`, `P.M14037 377–385`):
[statement](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L382-L390) and
[pointwise step](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L412-L437). With $G\ge0$
(`w551391`, `P.M14037 434–439`) this is $R(x)+G\le A+B+T+4\log6$.

Now eliminate. Put $H=h(x)+G$, $L=\log|\operatorname{disc}F|/d$, $0<\epsilon<1/5$. The global comparisons
[statement](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L207-L216) give $D\le H$,
$3A\le H$, $2B\le H+\log2$, hence $A+B\le H/3+(H+\log2)/2=5H/6+\log2/2$. Sharp abc (`w725609`, [`P.M24050 10–12`](../Edition/P/AdditionalResults/U/UniformNumberFieldAbcStatements.lean#L15-L17))
for $x\ne0,1$ gives $h(x)\le(1+\epsilon)(R(x)+L)+C$, so, using $G\ge0$ and the summed bound,

$$
H\le(1+\epsilon)(R(x)+G+L)+C\le(1+\epsilon)\bigl(A+B+T+4\log6+L\bigr)+C.
$$

Substituting $A+B$ and moving $5(1+\epsilon)H/6$ left gives
$\frac{1-5\epsilon}{6}H\le(1+\epsilon)(T+\tfrac12\log2+4\log6+L)+C$. Halving
$\log2+8\log6\le16$ (`w862894`, [`P.M14037 468–480`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L473-L485), from $\log(2\cdot6^8)$ and $2.7^{16}\le e^{16}$:
[reading](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L473-L485)) absorbs the constant
into $(1+\epsilon)(T+8+L)+C$; and $\max(D,h(j)-\log1728)\le H$ uses
$h(j)-\log1728\le h(j/1728)$ from $h(j)\le h(j/1728)+h(1728)$ and $h(1728)\le\log1728$ (`w613216`, `w614190`,
`P.M14037 447–464`):
[height 1728](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L452-L469). This is the generic
branch of [`normalized_j_height_bound_of_aux`](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L487-L543) (`w075873`, `P.M14037 482–538`):
[generic elimination](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L521-L543).

The exceptional branch (`P.M14037 500–515`,
[reading](../Edition/P/Consequences/N/NormalizedJRadicalAndHeightEstimates.lean#L505-L520)) is shorter: if $c_4=0$
then $j=0$; if $c_6=0$ then $j=1728$ by `W.c_relation`, and in both cases $h(j)-\log1728\le0$. With
$D\le5T+12\log6$ (`w716368`) the maximum is $\le5T+12\log6$; multiply by $(1-5\epsilon)/6\ge0$. The $\log2$ room
comes from abc at $x=-1$: $h(-1)=0$ and $R(-1)\le\log2$ (`w398625`, `P.M14037 344–375`) give
$0\le(1+\epsilon)(\log2+L)+C$, after which `nlinarith` closes. Both branches give `w044962` ([`P.M44073 225–228`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L231-L234)).

For $(D,h(j))$, put $x=m\ge0$ in the clearing lemma, so $\epsilon=1/(36m+41)\in(0,1/5)$
([auxiliary bounds](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L13-L18), `w961994`,
`w887227`, `P.M20432 8–13`). The lemma [`six_plus_epsilon_of_aux_inequality`](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L20-L40) (`w115744`, `P.M20432 15–35`)
[multiplies by $36x+41$](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L20-L40): the left
factor becomes $(36x+41)(1-5\epsilon)/6=6x+6$, the right side becomes
$(36x+42)(T+8+L)+(36x+41)c$ with $c=C(d,36m+40)\ge0$, and with
$(6+1/(x+1))(T+L)=6(6x+7)(T+L)/(6x+6)$ the difference of the two cleared sides is
$(6x+6)(7c+56)-(36x+41)c-48(6x+7)=(6x+1)c+48x\ge0$, which is what `nlinarith [mul_nonneg hx hc]` checks.
Projecting: `le_max_left` is $D$; for $h(j)$ use `le_max_right` and $\log1728<8$ (`w141654`, [`P.M20432 37–45`](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L42-L50),
via $1728<2.7^8\le e^8$:
[reading](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L42-L50)), so $7c+56$ plus
$\log1728$ fits inside the common allowance $7c+72$:
[two projections](../Edition/P/Consequences/E/ExplicitSixPlusEpsilonHeightEstimate.lean#L52-L80) (`w766816`,
`P.M20432 47–75`).

The naive height is the same argument with $9$ for $8$, with the slack additive constant $72$ matching the common allowance $7C+72$. The lemma
[`naive_height_bound_of_sharp_abc`](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L31-L45) (`w292793`, [`P.M68303 26–40`](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L31-L45)):
[reading](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L31-L45) feeds
$-(1+\epsilon)\log2\le(1+\epsilon)L+K$ into the pointwise input `w103668` and, when $c_4 c_6\ne0$, applies abc to $x=j/1728$
(nonzero, $\ne1$, by `w415391`, `P.M68303 16–24`). The clearing lemma `le_six_add_inv_mul_add_error`
(`w012086`, `P.M68303 42–63`)
[over the common denominator $6(36e+41)$](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L47-L68)
(`field_simp`/`ring` identities `hl`, `hr`, `hg`, then `nlinarith`) gives
$M\le(6+1/(e+1))(T+E)+7K+72$. Its first projection (`w248187`, `P.M68303 98–115`) at $e=m$, index $36m+40$:
[reading](../Edition/P/Consequences/S/SharpAbcToGeneralisedSzpiro.lean#L103-L120). With
`w664660` ([`P.M18111 54–55`](../Edition/P/Consequences/D/DirectCorollaryAssembly.lean#L59-L60); type `w670095`, [`P.M22359 47–49`](../Edition/P/Consequences/E/ExplicitAbcCorollaryDependencies.lean#L53-L55)) this is `w408426` ([`P.M62298 23–27`](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L29-L33)).

The constant comes from specializing relative abc (`w412950`,
[source](../Edition/P/Arithmetic/E/ExplicitRelativeHeightInequality.lean#L12-L15), `P.M29007 7–10`) at
$k=\mathbb Q$: the $\log|\operatorname{disc}k|$ term vanishes and
$(1+\log[k:\mathbb Q])^E=1$ for every $E$
([specialization](../Edition/P/Arithmetic/E/ExplicitFactorialHeightBound.lean#L13-L21), `w968224`, `w981245`,
`P.M01979 7–15`). What remains is $C_0(d,t)=2^{2^{((d+3)!)^{160}(t+2)^2}}$ (`w592345`, [`P.M62298 7`](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L13)); at
$t=36m+40$, $(t+2)^2=(36m+42)^2$, giving
$7\cdot2^{2^{((d+3)!)^{160}(36m+42)^2}}+72$ (`w897224`, `P.M62298 9–12`):
[computation](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L15-L18) and the packaged triple
at [lines 29–33](../Edition/P/Arithmetic/E/ExplicitDoubleExponentialSzpiroBounds.lean#L29-L33) (project-01).
The public wrapper only rewrites definitional equalities (`w685450` etc.):
[definitions](../Edition/Statements/SzpiroConjectureSharpProvedF.lean#L15-L32),
[result](../Edition/Statements/SzpiroConjectureSharpProvedF.lean#L34-L41) (`w791800.w765667`, original lines 8–34).

### Part Q (project-10), first chain: integrability and the disk

Let $f(x)=4x^3+b_2x^2+2b_4x+b_6$ (`w526547`, project-10 [`P.M22568 10–11`](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L16-L17)), $\mathcal A=2\int|f|^{-1}$
(`w019722`, `P.M22568 13`), $S=\max(|c_4|^3,|c_6|^2)$ (`w019674`, `P.M22568 23`):
[definitions](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L16-L32).

Integrability (`w005071`, project-10 [`P.M45237 96–142`](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L102-L148)) uses distinct roots: $\Delta\ne0$ makes the
two-torsion discriminant (a product of squared differences) nonzero, so over $\mathbb C$
$f(t)=4(t-x)(t-y)(t-z)$ with $x,y,z$ pairwise distinct, by
`linear_combination t^2*hb + t*hc + hd`:
[distinct factors](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L16-L34) (`w699135`,
`P.M45237 10–28`). Off the roots, partial fractions
$((t-x)(t-y)(t-z))^{-1}=\sum_{\mathrm{cyc}}((x-y)(x-z))^{-1}(t-x)^{-1}$ (`field_simp; ring`) and
`norm_add₃_le` give
[partial fractions](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L36-L62) (`w824713`,
`P.M45237 30–56`); at a root the left side is $0$ in Lean's convention $\|0\|^{-1}=0$ and the right side is
nonnegative. Far away, if
$\|t\|>1+2M$ ($M=\|x\|+\|y\|+\|z\|$) then $\|t-e\|\ge(1+\|t\|)/4$ (`norm_sub_norm_le`, `linarith`), the product
is $\ge((1+\|t\|)/4)^3$, and inverting against the factor $4$ gives $16(1+\|t\|)^{-3}$:
[tail](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L64-L90) (`w164670`, `P.M45237 58–84`).
Near a root, $\|t\|^{-1}$ is locally integrable on $\mathbb C$ since $1<2=\dim_{\mathbb R}\mathbb C$
(`locallyIntegrable_of_norm_le_rpow`, `integrableOn_isCompact`):
[local](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L92-L100) (`w493361`, `P.M45237 86–94`).
`Integrable.mono'` then assembles: majorant = three translated indicators (closed ball radius $1+3M$) times the
partial-fraction coefficients plus the tail, integrable by `comp_sub_right`/`const_mul`/`add` and
`integrable_one_add_norm`. The cubic is continuous (`fun_prop`), so its reciprocal norm is measurable. For $\|t\|\le1+2M$ the shifts lie
in that ball so the indicators are true inverse distances and $\|4u\|^{-1}\le\|u\|^{-1}$, while for
$\|t\|>1+2M$ the tail bound applies:
[majorant](../Edition/P/Consequences/C/ComplexCubicReciprocalIntegrability.lean#L102-L148).

The lower bound (`w856556`, project-10 [`P.M21472 50–96`](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L55-L101)) translates to the depressed cubic
$f(u-b_2/12)=4u^3-(c_4/12)u-c_6/216$ by `ring`
([reading](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L15-L18), `w242846`, `P.M21472 10–13`).
The zero set is finite, hence null, so $f\ne0$ a.e.:
[a.e. nonzero](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L20-L33) (`w867123`, `P.M21472 15–28`).
Put $R=S^{1/6}$: $S>0$ since $c_4=c_6=0$ would give $\Delta=0$ (`linear_combination h/1728` on `W.c_relation`);
$R^6=S$, and $\|c_4\|^3\le S$, $\|c_6\|^2\le S$ give $\|c_4\|\le R^2$, $\|c_6\|\le R^3$ (`pow_le_pow_iff_left₀`):
[$S>0$, bounds on $R$](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L57-L82). On
$|x+b_2/12|<R$, $|f|\le4R^3+R^3/12+R^3/216\le5R^3$
([norm on ball](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L35-L53), `w106908`,
`P.M21472 30–48`). So $(5R^3)^{-1}\le|f|^{-1}$ a.e. on the ball (`inv_anti₀`), and
`setIntegral_le_integral` extends the ball integral to $\mathbb C$. By `Complex.volume_ball` the ball
contributes $\pi R^2(5R^3)^{-1}=\pi/(5R)$; times the factor $2$ in $\mathcal A$ and $\pi>3$ this is
$\ge R^{-1}=S^{-1/6}$:
[disk integral](../Edition/P/Consequences/C/ComplexPeriodLowerBoundFromDisk.lean#L83-L101). This proves
[`ComplexLowerBoundOfIntegrability`](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L101) (`w893970` = [`ComplexPeriodIntegrability`](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L95-L96) (`w034334`) → [`ComplexPeriodLowerBound`](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L98-L99) (`w001507`)):
[statement](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L95-L101) (`P.M22568 89–95`).

Over $\mathbb Z$, $S$ for the complex base change is $\max(|c_4|^3,(c_6)^2)$ (`Complex.norm_intCast`, `sq_abs`:
[reading](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L15-L18), `w561284`), and
$1728|\Delta|\le2S$ from `W.c_relation` by `abs_sub` (`w388790`):
[reading](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L20-L31). Taking logs in
$S^{-1/6}\le\mathcal A$ gives $h_{\mathrm{int}}=-\tfrac12\log\mathcal A\le\tfrac1{12}\log S$ (`w525877`):
[reading](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L33-L43). With the abc bound
$S\le6^{12}(K(36T_W)^{1+\epsilon})^{6/(1-5\epsilon)}$, splitting logs and using
$\tfrac1{12}\bigl(12\log6+\tfrac6{1-5\epsilon}(\log K+(1+\epsilon)\log36T_W)\bigr)
=\log6+\tfrac{\log K+(1+\epsilon)\log36T_W}{2(1-5\epsilon)}$ (`field_simp; ring`) gives $\log B_{T_W}$
(`w646609`, [`P.M16585 40–77`](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L45-L82)):
[log computation](../Edition/P/Consequences/E/ExplicitFaltingsBoundFromInvariants.lean#L45-L82). In project-10 this
is wired as `w022911` ([`P.M74234 58–60`](../Edition/P/Consequences/M/MainCurveTheoremsPart2.lean#L64-L66)):
[MainCurveTheoremsPart2](../Edition/P/Consequences/M/MainCurveTheoremsPart2.lean#L64-L66), plugging `w005071` and
`w856556` into `w587507` ([`P.M74488 54–58`](../Edition/P/Consequences/A/AbcFaltingsEquivalenceAssembly.lean#L60-L64)) to get `ExplicitAbcFaltingsBound` (`w835793`):
[statement](../Edition/P/Consequences/E/EllipticPeriodsAndHeightConductorBounds.lean#L87-L91).

### Part Q (project-10), second chain: divisor count and final assembly

For $k\ge1$, $\tau(m)\le(2k)^{2^k}m^{1/k}$ (`w564066`, project-10 [`P.M47223 72–104`](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L78-L110); type `w307547`). The
prime-power step is, for prime $p$,
$e+1\le(\text{if }p<2^k\text{ then }2k\text{ else }1)(p^e)^{1/k}$ (`w891139`, `P.M47223 43–70`):
[prime power factor](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L49-L76). Write
$(p^e)^{1/k}=(p^{1/k})^e$. If $p<2^k$: Bernoulli (`one_add_mul_le_pow`) gives $1+e(r-1)\le r^e$, hence
$e+1\le\max(1,1/(r-1))r^e$ for $r>1$ (`w807105`):
[Bernoulli step](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L14-L25). At $r=2^{1/k}$,
$1+\tfrac1{2k}\le2^{1/k}$ because $\log2>\tfrac12$ (`Real.log_two_gt_d9`, `Real.add_one_le_exp`), so
$r-1\ge1/(2k)$ and the max is $\le2k$ (`w446588`, `w791142`):
[two lemmas](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L27-L47); then
$(2^{1/k})^e\le(p^{1/k})^e$ since $2\le p$. If $p\ge2^k$: $(2^k)^{1/k}=2\le p^{1/k}$ (`Real.rpow_le_rpow`)
and $e+1\le2^e$ (`Nat.lt_two_pow_self`), no penalty. Multiplying over $p\mid m$ using
$\tau(m)=\prod(e_p+1)$ (`Nat.card_divisors`) and $m^{1/k}=\prod p^{e_p/k}$ (`Real.finsetProd_rpow`):
penalties contribute $(2k)^{\#\{p\mid m:p<2^k\}}\le(2k)^{2^k}$ since those primes lie in
`Finset.range (2^k)` (`Finset.card_le_card`, `pow_le_pow_right₀`); $m=0$ is trivial. Full proof:
[product argument](../Edition/P/Consequences/E/ExplicitDivisorCountBoundProof.lean#L78-L110).

Now take a globally minimal integral equation with $\Delta\ne0$ and replace $T_W$ by the conductor $N$. For $p\mid\Delta$ the local estimates ([`P.M93117 21–29`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L26-L34)) give exponent
$1$ if $p\nmid c_4$ and between $2$ and $2+v_p(1728)$ if $p\mid c_4$
([reading](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L26-L34));
hence $N=\prod_{p\mid\Delta}p^{\text{exponent}_p}$ is a finite product (`w387742`):
[conductor product](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L36-L53). Each weighted-radical
factor ($p^2$ if $p\mid c_4$, else $p$, from
[definition](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L17-L23), `w537826` / `w445573`) divides the corresponding conductor factor $p^{\text{exponent}_p}$ (since the exponent is $\ge2$, resp. $1$), so
$T_W\mid N$ and $1\le N$ (`w385480`, `P.M93117 61–71`), whence $T_W\ge1$ and $T_W\le N$ by
`Nat.pos_of_dvd_of_pos`/`Nat.le_of_dvd` in the assembly below:
[divisibility](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L66-L76).

Assume $0<\epsilon<1/5$ and $K\ge1$. For $B_a=6(K(36a)^{1+\epsilon})^{1/(2(1-5\epsilon))}$ (`w707298`), project-10 `P.M75345` proves monotonicity in $a$
(`w980737`, 21–30, `gcongr`), positivity for $a\ge1$ (`w055908`, 32–38), the twelfth power
$B_a^{12}=6^{12}(K(36a)^{1+\epsilon})^{6/(1-5\epsilon)}$ (`w466370`, 40–49) and
$\log B_a=\log6+(\log K+(1+\epsilon)\log36a)/(2(1-5\epsilon))$ (`w467298`, 51–61):
[helpers](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L26-L66). The assembly
[`conductor_bound_of_abc_and_divisibility`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L68-L102) (`w689739`, `P.M75345 63–97`) rewrites the right side of the abc bound at $T_W$
(`w636706`, 16–19) as $B_{T_W}^{12}$ and uses $B_{T_W}^{12}\le B_N^{12}$. It rewrites the Faltings bound
as $\log B_{T_W}$ and enlarges it to $\log B_N$ (`log_le_log`). For the Tamagawa product it uses
$\prod_p i_p\le\tau(|\Delta|)$ (`w093067`:
[statement](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L43-L47)), then $\tau(|\Delta|)\le
(2k)^{2^k}|\Delta|^{1/k}$, $|\Delta|\le1728|\Delta|\le\max\{|c_4|^3,c_6^2,1728|\Delta|\}\le B_N^{12}$, and
$(B_N^{12})^{1/k}=B_N^{12/k}$ (`rpow_natCast`/`rpow_mul`, `ring_nf`):
[all three conclusions](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L68-L102).

Specializing at $\epsilon=1/(n+6)$, $K=\mathrm{tower}(3,12(n+5)+90)$ is `w066376` ([`P.M04824 15–25`](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L21-L31)):
[reading](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L21-L31), via `w322033`
(`P.M04824 9–10`) $=$ `w190578` ([`P.M56423 9–11`](../Edition/P/Consequences/C/CombinedAndSecondaryBoundAssembly.lean#L15-L17)) applied to `w689739`, with $0<\epsilon$ by `positivity`,
$\epsilon<1/5$ from $n\ge0$, and $1\le K$ by `Nat.one_le_two_pow`. Finally `Statements.SzpiroConjectureSharpProvedQ`
matches Ogg witnesses constructor by constructor (`w333539`, original lines 41–68; $\mathrm I^{\star}$ splits at
$0$), hence exponents and conductor (`w268921`, `w716796`), rewrites `OverRationals` (`w118672`) and transfers
`w066376` (`w765667`):
[conductor equality](../Edition/Statements/SzpiroConjectureSharpProvedQ.lean#L82-L99),
[height/index equalities](../Edition/Statements/SzpiroConjectureSharpProvedQ.lean#L27-L41).

### Part Q (project-10), third chain: Tate forms, discriminant valuations, and Tamagawa bounds

All five inputs of `tamagawaDivisorReduction` and the conductor-11 example are assembled in [`DivisibilityAndJointCorollaries`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L62-L120) (`P.M64755 56–114`, project-10). Apart from good reduction, where the index is shown to be $1$ directly, every local index bound reduces to one group-theoretic counting lemma, [`weighted_coset_index_bound`](../Edition/P/Consequences/W/WeightedCosetCoverIndexBound.lean#L24-L58) (`P.M67779 19–53`): for an additive subgroup $H\le G$ such that $G$ is covered by $H$, a list $S$ of single-coset sets ($a-b\in H$ for $a,b\in A$), and a list $T$ of opposite-coset-pair sets ($a-b\in H$ or $a+b\in H$ for $a,b\in B$), mapping the finite set $`\{0\}\cup\{c_A:A\in S\}\cup\{\pm c_B:B\in T\}`$ of chosen representatives surjectively onto $G/H$ yields $1\le[G:H]\le 1+|S|+2|T|$.

**1. Global minimality forces a Tate form (`TateNormalFormExists`, `P.M22598`).**
[`divisibility_assembly_input`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L62) applies [`global_minimality_excludes_local_drop`](../Edition/P/Consequences/P/PadicChangesAndGlobalMinimality.lean#L93-L100) (`P.M22598 87–94`) to the Tate-algorithm dichotomy [`exists_tate_form_or_scalable_model`](../Edition/P/Consequences/E/EffectiveConductorCountingAssembly.lean#L87-L90) (`P.M77214`, cited by statement here). For a globally minimal integral $W$ with $\Delta\ne0$ and a prime $p$, the dichotomy gives $r,s,t\in\mathbb Z_p$ so that $W'=\langle 1,r,s,t\rangle\cdot W_{\mathbb Z_p}$ is either in the Tate form of some $\kappa$ or satisfies `HasCoefficientOrders2 W' 1 2 3 4 6`. In the second branch, [`exists_integral_change_of_padic_orders`](../Edition/P/Consequences/P/PadicChangesAndGlobalMinimality.lean#L30-L56) (`P.M22598 24–50`) approximates $r,s,t$ modulo $p^6$ by integers $r_0,s_0,t_0$ using `PadicInt.appr x 6` ([lines 19–28](../Edition/P/Consequences/P/PadicChangesAndGlobalMinimality.lean#L19-L28)), keeping $p^i\mid a_i$ ($i=1,2,3,4,6$) on $C\cdot W$ for $C=\langle 1,r_0,s_0,t_0\rangle\in\mathrm{VariableChange}\ \mathbb Z$. Dividing the coefficients by $p^i$ via $u=p$ yields an integral model $W_1$ with $W.\Delta=p^{12}W_1.\Delta$ ([`exists_model_dividing_delta_by_pow`](../Edition/P/Consequences/P/PadicChangesAndGlobalMinimality.lean#L58-L72), `P.M22598 52–66`), contradicting `ImportedIsGloballyMinimal W` since $|p^{12}|>1$ ([`not_minimal_of_coefficient_orders`](../Edition/P/Consequences/P/PadicChangesAndGlobalMinimality.lean#L74-L91), `P.M22598 68–85`).

**2. Discriminant valuations for additive types (`AdditiveDiscValuationBound`, `P.M93194`, `P.M75468`, `P.M45786`, `P.M02885`, `P.M66710`, `P.M77063`).**
[`joint_input_of_auxiliary_results`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L64-L71) combines lower and upper valuation bounds in [`combine_small_prime_discriminant_bounds`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L57-L76) (`P.M77063 52–71`):

* *Lower bound and $`p\mid c_4`$.* [`non_type_i_bounds_of_star_bound`](../Edition/P/Consequences/A/AdditiveReductionInvariantDivisibility.lean#L108-L143) (`P.M93194 103–138`) proves $`p\mid c_4`$ and $p^{\operatorname{componentCount}(\kappa)+1}\mid\Delta$ directly from the $b$-invariant orders of `HasCuspAtOrigin2` / `HasCoefficientOrders2` via [`pow_dvd_disc_of_b_orders`](../Edition/P/Consequences/A/AdditiveReductionInvariantDivisibility.lean#L34-L43) (`P.M93194 29–38`) for $`\mathrm{II},\mathrm{III},\mathrm{IV},\mathrm{I}_0^*,\mathrm{IV}^*,\mathrm{III}^*,\mathrm{II}^*`$, delegating $`\mathrm{I}_{n+1}^*`$ to `star_invariant_bounds` (cited by statement).
* *Splitting by $`p=2`$, $`p=3`$, and $`p\ge5`$.* Using `padicValNat 2 1728 = 6` and `padicValNat 3 1728 = 3` ([lines 20–26](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L20-L26), `P.M77063 15–21`), `combine_small_prime_discriminant_bounds` reduces $v(\Delta)\le\operatorname{componentCount}(\kappa)+1+v_p(1728)$ to $v(\Delta)<\operatorname{componentCount}(\kappa)+8$ at $p=2$ ([`tate_discriminant_bound_two`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L28-L42)), $v(\Delta)<\operatorname{componentCount}(\kappa)+5$ at $p=3$ ([`tate_discriminant_bound_three`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L44-L55)), and exact valuation $v(\Delta)=\operatorname{componentCount}(\kappa)+1$ at $p\ge5$ from `tate_formulas_from_additive_cases` (cited by statement).
* *Exact $`b_8`$ order and the star upper bounds at $`2`$ and $`3`$.* For $`\mathrm{I}_n^*`$ ($`n\ge1`$), [`exact_b8_order_of_star_conditions`](../Edition/P/Consequences/E/ExactStarModelB8Order.lean#L52-L82) (`P.M75468 47–77`) proves $`p^{n+4}\mid b_8`$ and $`p^{n+5}\nmid b_8`$ by isolating $`-(a_4^2-4a_2a_6)`$ when $`n`$ is even and $`a_2b_6`$ when $`n`$ is odd. At $`p=3`$, [`three_adic_star_disc_of_b8_order`](../Edition/P/Consequences/T/ThreeAdicStarDiscriminantReduction.lean#L70-L100) (`P.M45786 65–95`) handles $`\mathrm{I}_0^*`$ through the congruence $`p^7\mid\Delta-16\,\mathrm{cubicDisc}_2(W)`$ ([lines 47–59](../Edition/P/Consequences/T/ThreeAdicStarDiscriminantReduction.lean#L47-L59), `P.M45786 42–54`) with $`3\nmid16`$, and handles $`\mathrm{I}_{n+1}^*`$ by showing $`v_3(b_2)=1`$ (as $`3\nmid4`$) and $`v_3(b_8)=n+5`$ give $`-b_2^2b_8`$ exact valuation $`n+7`$, strictly below all other terms of $`\Delta`$. At $`p=2`$, for odd $`\mathrm{I}_{2j+1}^*`$, [`two_adic_weierstrass_disc_bound`](../Edition/P/Consequences/T/TwoAdicDiscriminantValuationBound.lean#L52-L81) (`P.M02885 46–75`) discards its `StarB8ExactOrder` argument and factors $`\Delta=2^{2(j+2)+e}u`$ with $`2\nmid u`$ and $`e\le7`$ ([`scaled_discriminant_two_val_le_seven`](../Edition/P/Consequences/T/TwoAdicDiscriminantValuationBound.lean#L31-L50), `P.M02885 25–44`), giving $`v_2(\Delta)\le 2j+11<(2j+6)+8`$. For positive even $`\mathrm{I}_{2i+2}^*`$, [`even_index_two_adic_bound`](../Edition/P/Consequences/T/TwoAdicDiscriminantNondivisibility.lean#L70-L103) (`P.M66710 65–98`) writes $b_8=2^{2i+6}w$ ($w$ odd) from `StarB8ExactOrder`, extracts $w=(\alpha^2+2\beta)(\gamma^2+2\varepsilon)-(\delta+\alpha\gamma)^2$ from `W.b_relation`, and checks by parity that $2^5\nmid\Delta/2^{2i+10}$ ([lines 38–68](../Edition/P/Consequences/T/TwoAdicDiscriminantNondivisibility.lean#L38-L68), `P.M66710 33–63`). The remaining small-prime bounds for fixed symbols (`two_adic_discriminant_exclusions`, `typeIII_and_typeIIIStar_disc_bounds`, `two_adic_star_disc_caps`, `three_adic_tate_discriminant_bounds`, `three_adic_exceptional_star_bounds`) stay cited by statement.

**3. Variable-change invariance and subgroup closure (`TamagawaIndexInvariant` and `NonsingularPointsSubgroup`, `P.M09659`, `P.M20837`, `P.M76227`, `P.M75873`, `P.M88485`).**
In [`LocalTamagawaIndexCriteria`](../Edition/P/Consequences/L/LocalTamagawaIndexCriteria.lean#L20-L21) (`P.M46548 14–15`), `HasSingularReduction W x y` means $`\|x\|\le1`$, $`\|2y+a_1x+a_3\|<1`$, and $`\|a_1y-(3x^2+2a_2x+a_4)\|<1`$.
[`singular_reduction_of_close_x`](../Edition/P/Consequences/P/PadicSingularReductionStability.lean#L43-L81) (`P.M09659 38–76`) proves that if $(x_0,y_0)$ has singular reduction and $`\|x-x_0\|<1`$, subtracting the two affine equations forces $`\|y-y_0\|<1`$ by ultrametric dominance, preserving both derivative bounds.
[`padic_variable_change_iff`](../Edition/P/Consequences/P/PadicVariableChangeInvariance.lean#L59-L100) (`P.M20837 54–95`) uses $`\|u\|=1`$ for $C\in\mathrm{VariableChange}\ \mathbb Z_p$ to scale the affine equation by $u^6$, $2y+a_1x+a_3$ by $u^3$, and $a_1y-(3x^2+2a_2x+a_4)$ by $u^4$ minus $s$ times the $u^3$ derivative, establishing equivalence of `HasSingularReduction`.
[`reduction_change_of_point_equiv`](../Edition/P/Consequences/N/NonsingularReductionUnderVariableChange.lean#L55-L66) (`P.M76227 50–61`, supplying [`common_input_of_three_results`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L85-L87)) combines these with the additive equivalence `exists_variable_change_add_equiv` (cited by statement, recording only the $x$-coordinate formula $X=u^2x+r$): [`nonsingular_iff_equiv_nonsingular`](../Edition/P/Consequences/N/NonsingularReductionUnderVariableChange.lean#L29-L53) (`P.M76227 24–48`) applies `padic_variable_change_iff` to the algebraic image $(X,Y_{\mathrm{alg}})$ and invokes `singular_reduction_of_close_x` at $X-X=0$ to transfer singularity to the actual $y$-coordinate of $e(P)$, after which `AddSubgroup.index_map_equiv` equates the indices.
In parallel, [`singular_add_of_stability`](../Edition/P/Consequences/S/SingularReductionAdditionFromStability.lean#L46-L80) (`P.M75873 41–75`) shows that adding a nonsingular point $Q$ to a singular point $P$ stays singular (since $`\|x-x_0\|\ge1`$ forces $`\|x(P+Q)-x_0\|<1`$ by [`third_norm_lt_one_of_sum_mul`](../Edition/P/Consequences/S/SingularReductionAdditionFromStability.lean#L15-L43), `P.M75873 10–38`, and stability transfers singularity from $P$ to $P+Q$), and [`nonsingular_closure_of_singular_add`](../Edition/P/Consequences/N/NonsingularReductionClosure.lean#L17-L29) (`P.M88485 12–24`) deduces `NonsingularPointsSubgroup` (`closure = importedNonsingularPoints`, [`auxiliary_corollary_of_composition`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L82-L83)).

**4. Additive Tamagawa bounds via weighted coset covers (`AdditiveTamagawaBound`, `P.M34424`, `P.M43607`, `P.M33442`, `P.M34164`, `P.M19084`, `P.M13731`, `P.M62704`, `P.M19612`, `P.M08447`, `P.M73179`, `P.M93962`, `P.M85932`, `P.M77063`).**
[`first_joint_of_common_input`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L102-L103) invokes [`combine_tate_index_cases`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L97-L105) (`P.M77063 92–100`) in three steps:

* *Normalizing to $`p\mid a_i`$ and shrinking singular coordinates.* [`exists_variable_change_all_div_p`](../Edition/P/Consequences/S/ShearToMakeAllCoefficientsDivisible.lean#L91-L110) (`P.M34424 86–105`) applies a shear $\langle 1,0,s,0\rangle$ for types $\mathrm{II},\mathrm{III},\mathrm{IV}$ (taking $s=a_2$ mod $2$ when $p=2$ and $s=-a_1/2$ mod $p$ when $p$ is odd from $p\mid b_2$, [lines 22–37](../Edition/P/Consequences/S/ShearToMakeAllCoefficientsDivisible.lean#L22-L37)) and the identity for starred types so every $a_i$ is divisible by $p$ while preserving the Tate form. [`singular_coordinates_lt_one`](../Edition/P/Consequences/P/PadicSingularCoordinatesAtOrigin.lean#L43-L111) (`P.M43607 38–106`) then shows every singular point has $`\|x\|<1`$ and $`\|y\|<1`$: assuming $`\|x\|=1`$ forces $`\|y\|=1`$, hence $`\|2\|<1`$ from the $y$-derivative and $`\|3\|<1`$ from the $x$-derivative ([lines 86–100](../Edition/P/Consequences/P/PadicSingularCoordinatesAtOrigin.lean#L86-L100)), contradicting $`\|3-2\|=1`$.
* *From slope norm bounds to coset covers.* [`addition_bound_of_slope_norm`](../Edition/P/Consequences/P/PadicSlopeAndAdditionBounds.lean#L95-L103) (`P.M33442 90–98`) proves `SumLandsInNonsingular`: when $`\|x_1\|,\|x_2\|<1`$ and for some $r>0$ either $`\|x_1-x_2\|\le r\le\|y_1-y_2\|`$ or $`\|y_1+y_2+a_1x_1+a_3\|\le r\le\|x_1^2+x_1x_2+x_2^2+a_2(x_1+x_2)+a_4-a_1y_2\|`$, either $P_1+P_2=0$ (already nonsingular) or the slope satisfies $`\|\ell\|\ge1`$ ([lines 52–92](../Edition/P/Consequences/P/PadicSlopeAndAdditionBounds.lean#L52-L92)), making $`\|x(P_1+P_2)\|=\|\ell^2+\dots\|\ge1`$ ([lines 27–44](../Edition/P/Consequences/P/PadicSlopeAndAdditionBounds.lean#L27-L44)) and excluding singular reduction. [`index_bound_of_point_cover`](../Edition/P/Consequences/P/PadicPointCoversAndSubgroupIndex.lean#L51-L102) (`P.M34164 46–97`) converts a `HasWeightedReductionCover W m` (single-coset sets $S$ and paired-coset sets $T$ of $x$-coordinates of origin-reducing points with $|S|+2|T|\le m$, [`P.M46548 33–46`](../Edition/P/Consequences/L/LocalTamagawaIndexCriteria.lean#L39-L52)) into an application of `weighted_coset_index_bound` for $`H=\mathrm{closure}(\mathrm{importedNonsingularPoints}\,W)`$, negating the second point ([lines 34–48](../Edition/P/Consequences/P/PadicPointCoversAndSubgroupIndex.lean#L34-L48)) so each $A\in S$ gives $P_1-P_2\in H$ and each $B\in T$ gives $P_1-P_2\in H$ or $P_1+P_2\in H$, yielding $1\le i_p\le m+1$.
* *Covers for every additive Kodaira type.* The common $p$-adic induction is [`padic_product_divisibility`](../Edition/P/Consequences/P/PadicDivisibilityOfShiftedProducts.lean#L18-L34) (`P.M19084 13–29`): if $p^{k+1}\mid c$ and $p^{2k+1}\mid y(y+c)$ in $\mathbb Z_p$, then $p^{k+1}\mid y$.
  * Types $\mathrm{II},\mathrm{III},\mathrm{IV}$ ([`additive_reduction_index_cases`](../Edition/P/Consequences/K/KodairaTypeIIAndIVIndex.lean#L80-L87), `P.M13731 75–82`) and $`\mathrm{II}^*,\mathrm{III}^*,\mathrm{IV}^*`$ ([`exceptional_star_covers_of_dvd`](../Edition/P/Consequences/E/ExceptionalStarReductionCovers.lean#L88-L95), `P.M62704 83–90`): $`(|S|,|T|)=(0,0)`$ for $`\mathrm{II}`$ and $`\mathrm{II}^*`$ (an origin point forces $p^2\mid a_6$, resp. $p^6\mid a_6$, giving $m=0$ and $i_p\le1$); $(1,0)$ with $S=[\mathrm{univ}]$ for $\mathrm{III}$ and $`\mathrm{III}^*`$ ($`m=1`$, $`i_p\le2`$); and $`(0,1)`$ with $`T=[\mathrm{univ}]`$ for $`\mathrm{IV}`$ and $`\mathrm{IV}^*`$ ($m=2$, $i_p\le3$).
  * Type $\mathrm{I}_0^*$ ([`zero_star_cover_of_divisibility`](../Edition/P/Consequences/S/SingularPointDiscriminantDivisibility.lean#L53-L96), `P.M19612 47–90`): every origin point has $p^2\mid y$ and $x/p$ reducing modulo $p$ to a root $\rho\in\mathbb F_p$ of the monic cubic $P(X)=X^3+\bar a_2X^2+\bar a_4X+\bar a_6$, where $\bar a_2,\bar a_4,\bar a_6\in\mathbb F_p$ are the reductions modulo $p$ of the rescaled coefficients $a_2/p$, $a_4/p^2$, and $a_6/p^3$ ([lines 58–62](../Edition/P/Consequences/S/SingularPointDiscriminantDivisibility.lean#L58-L62)); each root gives a single-coset set $A(\rho)$ via [`cubic_disc_scaling_identity`](../Edition/P/Consequences/S/SingularPointDiscriminantDivisibility.lean#L16-L27) (`P.M19612 10–21`) and $p^7\nmid\mathrm{cubicDisc}_2(W)$, so $|S|\le\deg P\le3$, $|T|=0$, and $m=3$ ($i_p\le4$).
  * Type $\mathrm{I}_n^*$ ($n\ge1$): [`star_coordinate_divisibility_of_split`](../Edition/P/Consequences/S/StarModelCoordinateDivisibility.lean#L73-L105) (`P.M08447 68–100`) proves $p^2\mid y$ and either $p^2\mid x+a_2$ or $p^{(n+3)/2}\mid x$ by climbing the $p$-adic order of $x$ ([lines 51–71](../Edition/P/Consequences/S/StarModelCoordinateDivisibility.lean#L51-L71), [lines 94–103](../Edition/P/Consequences/S/StarModelCoordinateDivisibility.lean#L94-L103)), and [`singular_point_difference_bound`](../Edition/P/Consequences/S/SingularReductionPointDifference.lean#L27-L49) (`P.M73179 22–44`) proves $`\{x:p^2\mid x+a_2\}`$ is a single-coset set from $p^2\nmid a_2$. For odd $n=2k+1$, [`odd_star_cover_of_coordinate_criteria`](../Edition/P/Consequences/O/OddStarReductionCover.lean#L35-L51) (`P.M93962 30–46`) places $`\{x:p^{k+2}\mid x\}`$ in $T$ using $p^{2k+5}\nmid b_6$, giving $(|S|,|T|)=(1,1)$ ($m=3$, matching $\mathbb Z/4\mathbb Z$). For even $n=2k+2$, [`even_star_cover_of_coordinate_criteria`](../Edition/P/Consequences/E/EvenStarReductionCoordinateCovers.lean#L93-L134) (`P.M85932 88–129`) splits $`\{x:p^{k+2}\mid x\}`$ around one witness $x_0$ into two single-coset sets ($p^{k+3}\mid x-x_0$ and $p^{k+4}\mid a_2(x+x_0)+a_4$, [lines 74–91](../Edition/P/Consequences/E/EvenStarReductionCoordinateCovers.lean#L74-L91)) using $p^{2k+7}\nmid a_4^2-4a_2a_6$, giving $|S|\le3$ and $|T|=0$ ($m=3$, matching $\mathbb Z/2\mathbb Z\times\mathbb Z/2\mathbb Z$). [`exists_tate_index_lt_component_count`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L78-L95) (`P.M77063 73–90`) checks $m+1\le\min(4,\operatorname{componentCount}(\kappa))$ across all cases.

**5. Multiplicative Tamagawa bounds (`MultiplicativeTamagawaBound`, `P.M52698`, `P.M48835`, `P.M47150`, `P.M73161`, `P.M06023`, `P.M45151`, `P.M77063`).**
[`second_joint_of_common_input`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L111-L112) invokes [`combine_zero_and_positive_type_i_cases`](../Edition/P/Consequences/T/TateFormDiscriminantCaseBounds.lean#L107-L120) (`P.M77063 102–115`):

* *Good reduction ($`n=0`$).* [`local_index_one_of_good_reduction`](../Edition/P/Consequences/G/GoodReductionLocalIndexOne.lean#L70-L74) (`P.M52698 65–69`) shows that a singular point over $\mathbb Z_p$ has $`\|y\|\le1`$ ([lines 21–39](../Edition/P/Consequences/G/GoodReductionLocalIndexOne.lean#L21-L39)) and reduces to a singular point of $W\bmod p$, forcing $p\mid\Delta$ ([lines 41–67](../Edition/P/Consequences/G/GoodReductionLocalIndexOne.lean#L41-L67)); thus $p\nmid\Delta$ forces `importedNonsingularPoints W = Set.univ` and $i_p=1$.
* *Multiplicative reduction ($`n>0`$).* Because $p\nmid c_4$, $c_4$ is a $p$-adic unit, so [`exists_model_b8_assoc_disc`](../Edition/P/Consequences/P/PadicMultiplicativeReductionModel.lean#L51-L82) (`P.M48835 46–77`) shifts by $r=(18b_6-b_2b_4)/c_4\in\mathbb Z_p$; the polynomial identities $c_4^2(C\cdot W).b_4=-72\Delta$ and $c_4^3(C\cdot W).b_6=4c_6\Delta$ ([lines 20–35](../Edition/P/Consequences/P/PadicMultiplicativeReductionModel.lean#L20-L35)) make $(C\cdot W).b_2$ a unit and $(C\cdot W).b_8$ associate to $\Delta$ (`IsMultiplicativeNormalForm`), hence $v((C\cdot W).b_8)\le n$. On such a model, [`singular_reduction_norm_x_lt_one`](../Edition/P/Consequences/S/SingularReductionFromSmallBInvariants.lean#L73-L80) (`P.M47150 68–75`) proves $`\|x\|<1`$ for every singular point (subtracting $b_2+4x$ and $b_2+3x$, both shown to have norm $<1$ when $`\|x\|=1`$, [lines 49–71](../Edition/P/Consequences/S/SingularReductionFromSmallBInvariants.lean#L49-L71)). Using the imported `truncated_x_addition_law` (cited by statement) on `truncatedXSize` $`s(R)=\max(\min(\|x(R)\|,1),\sqrt{\|b_8\|})`$, [`nonsingularity_of_size_comparison`](../Edition/P/Consequences/P/PadicTruncatedSizeAndNonsingularity.lean#L56-L86) (`P.M06023 51–81`) shows that equal $`\|x\|`$-shells give $`P-Q\in\mathrm{importedNonsingularPoints}\,W`$ or $`P+Q\in\mathrm{importedNonsingularPoints}\,W`$, while pairs with $`\|x\|^2\le\|b_8\|`$ give $`P-Q\in\mathrm{importedNonsingularPoints}\,W`$. When $v(b_8)=2k+1$ is odd, [`odd_order_result_of_split_divisibility`](../Edition/P/Consequences/P/PadicQuadraticIntegralityAndOddOrders.lean#L31-L91) (`P.M73161 26–86`) excludes $`\|x\|^2\le\|b_8\|`$ (since $p^{k+1}\mid x$ forces $p^{k+1}\mid A=2y+a_1x+a_3$ and $p^{k+1}\mid B=3x^2+2a_2x+a_4-a_1y$, hence $p^{2k+2}\mid b_8$, contradiction). [`multiplicative_index_of_coset_criteria`](../Edition/P/Consequences/M/MultiplicativeIndexFromCosetCriteria.lean#L39-L83) (`P.M45151 34–78`) then applies `weighted_coset_index_bound` with $|T|=\lfloor(v(b_8)-1)/2\rfloor$ shells $`\{\|x\|=p^{-(i+1)}\}`$ and $|S|=1$ if $v(b_8)$ is even ($0$ if odd), giving $1+|S|+2|T|=v(b_8)\le n$.

**6. The conductor-11 Tamagawa product (`Conductor11Example`, `P.M62120`).**
[`elevenCurve_local_indices`](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L129-L142) (`P.M62120 124–137`) proves $\prod_p i_p=5$ for $[0,-1,1,-10,-20]$ ($\Delta=-11^5$, $c_4=496$). Away from $11$, type $`\mathrm{I}_0`$ ([lines 28–35](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L28-L35)) gives $`i_p=1`$ via `MultiplicativeTamagawaBound`. At $`p=11`$, [`elevenCurve_local_index_eq_five`](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L106-L127) (`P.M62120 101–122`) combines type $`\mathrm{I}_5`$ ($`1\le i_{11}\le5`$, [lines 37–45](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L37-L45)) with the point $`P=(5,5)`$ (proved over any characteristic-zero field and instantiated over $`\mathbb Q_{11}`$): explicit doubling gives $2P=(16,-61)$, $4P=-P$, and $5P=0$ ([lines 63–89](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L63-L89), `P.M62120 58–84`), while at $p=11$ its partial derivatives are $11$ and $-55$, so $P$ has singular reduction ([lines 93–104](../Edition/P/Consequences/L/LocalIndexOfConductorElevenCurve.lean#L93-L104), `P.M62120 88–99`). By `NonsingularPointsSubgroup`, $P$ lies outside $H=\mathrm{closure}(\mathrm{importedNonsingularPoints})$, so $P+H$ has prime order $5$ in $E(\mathbb Q_{11})/H$ (`addOrderOf_eq_prime`), forcing $5\mid i_{11}$ and hence $i_{11}=5$.

## Reading the originals

Use parts 1, 2 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) with the [inventory command](../CONTRIBUTING.md#trace-the-mathematics). These excerpts show the cancellation at 1728 and the disk estimate.

```sh
python3 scripts/inventory.py --read . project-01 P.M73883 | cat -n | sed -n '281,316p'
python3 scripts/inventory.py --read . project-10 P.M21472 | cat -n | sed -n '65,96p'
```
