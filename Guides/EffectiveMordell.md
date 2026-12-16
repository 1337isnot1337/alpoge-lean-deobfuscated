# Effective Mordell and the two meanings of genus

Why can a height theorem stated using valuations be applied to a curve whose genus is defined by differentials? The key is to compute the dimension of **one space of functions in two ways**. That comparison is the geometric half of this theorem. The arithmetic half bounds the coordinates of a point on a plane equation.

This guide follows project 03 of the Alpöge–Anonymous–Claude source. The [reading edition](../EntryPoints/project-03/EffectiveMordell.lean#L34-L52) names the two inputs and the deduction from them. The references below trace their proofs in the source. They do not constitute a new Lean build or an independent verification.

## What is bounded

Fix a number field $K$ of degree $d$, an embedding into $k=\overline{\mathbb Q}$, and $G\in K[X,Y]$ of total degree at most $\delta$. Write $h(z)=\mathrm{logHeight}_1(z)/d$ and suppose $h(G_m)\le H$ for each coefficient. Under the genus condition below, for every $P\in K^2$ with $G(P)=0$ and each $j\in\{0,1\}$, the conclusion is

$$
h(P_j)\le (15\delta d)^{2\cdot10^9 d}
(1+H+\log|\operatorname{disc}K|)+(15\delta d)^{4\cdot10^{16}d}.
$$

See `Statements.EffectiveMordell 15` and `Statements.EffectiveMordell 47–52`. The theorem concerns points on the specified affine equation. It does not supply an algorithm for finding such an equation from an abstract curve.

The actual `Statement` is a conjunction (`Statements.EffectiveMordell 101–107`). Its first part assumes `HasLargeHeight`, which encodes the following function-field condition. Its second part, `PlaneGenus`, proves the equivalence with a geometric condition. The corollary `JointStatement` uses the geometric hypothesis directly (`Statements.EffectiveMordell 109–119`).

Both conditions require $G$ to be irreducible after mapping its coefficients into $k$. Both ask for $x,y$ in a function field $L=k(x,y)$ with $x$ transcendental over $k$ and $G(x,y)=0$. These generators are distinct in role from the coordinates of $P$.

* **Divisors.** A place is a surjective discrete valuation trivial on $k^\times$. For a divisor $D$, let $\mathcal L(D)$ be the span of the functions $f$ with $\operatorname{ord}_v(f)\ge-D_v$ at every place. The condition asks for $g\ge2$ such that for every $D$ of sufficiently large degree, $\dim_k\mathcal L(D)+g=\deg D+1$. Lean writes the bound in multiplicative notation as `v.1 f ≤ WithZero.exp (D v)` (`Statements.EffectiveMordell 29–37`).
* **Differentials.** Here $L=k(C)$ for a smooth, proper, geometrically integral curve over $k$. For each point $q$ take the subspace of $\Omega_{L/k}$ spanned by $c\,du$ for $c,u$ in the image of the local ring at $q$. The intersection over all $q$ must have dimension at least two (`Statements.EffectiveMordell 62–77` and `Statements.EffectiveMordell 83–91, 102`). Smoothness is required of $C$. The plane equation itself may have singularities.

## Obtaining a smooth model

Start with the divisor condition. If $y$ were transcendental over $k(x)$, then $x,y$ would be algebraically independent, contradicting the nonzero relation $G(x,y)=0$. Thus $L/k(x)$ is finite. Also every element algebraic over $k$ lies in $k$ because $k$ is algebraically closed. These are exactly the two requirements in `P.M78056 12–14`. See `P.M59770 16–32` and `P.M59770 34–40`.

The model existence theorem `w101694`, exported at `P.M38697 181–189`, returns a curve $C$ and a $k$-isomorphism $e:k(C)\simeq L$ (`P.M78056 38–39`). To see how the curve arises, read `P.M65584 9–17` with its two inputs.

1. For a transcendental parameter $\varphi$, take the integral closures of $k[\varphi]$ and $k[\varphi^{-1}]$ inside $L$ (`P.M12134 14`). Their spectra are the two open charts in `P.M89778 10–21`. The pullback condition describes their intersection.
2. The second input identifies the resulting scheme with a smooth curve and recovers its function field (`P.M89778 87–89`). The assembly of these inputs is visible at `P.M65371 265–282`, where `s.w238089` is the theorem assigned in `P.M38697 176`.

The new coordinates are $e^{-1}(x),e^{-1}(y)$. Mapping the generated subfield proves that they still generate. Composing evaluation with $e$ proves that they satisfy the same polynomial (`P.M59770 40–51`).

## Why the genus agrees

The intermediate statement about a curve in `P.M78056 26–28` includes `w782387`, defined in `P.M37681 13–18`. For a nonconstant $\varphi$ put $r=[L:k(\varphi)]$. Let $V_m$ be the span of $f$ such that

* $f$ is integral over $k[\varphi]$, and
* $f/\varphi^m$ is integral over $k[\varphi^{-1}]$.

The statement gives $\dim_k V_m+g_C=mr+1$ for all sufficiently large $m$, with $g_C$ the dimension of the space of regular differentials. This dimension formula is an input to the comparison.

The calculation in `P.M07611 14–46` explains why it suffices.

1. Take $D_m=m(\varphi)_\infty$, with $(\varphi)_\infty$ the pole divisor counted with multiplicity. Then $\deg D_m=mr$. Choose $m$ large enough for both formulas (`P.M07611 17–22`).
2. In multiplicative notation the bound at a place is $v(f)\le\max(1,v(\varphi))^m$. Where $\varphi$ is regular this requires $f$ to be regular. At a pole it requires $f/\varphi^m$ to be regular. Lines `P.M07611 23–33` translate the inequality, and `P.M07611 34–42` use the valuation criterion for the two integrality conditions to identify $V_m=\mathcal L(D_m)$.
3. The two dimensions are now identical, and the right sides both equal $mr+1$. Subtraction gives equality of the genera. The uniqueness lemma `P.M09545 154–164` also shows that two divisor definitions agree by testing one divisor above both thresholds.

In the forward direction the proof transports the dimension formula along $e$ and identifies the given $g$ with $g_C$. In reverse it takes the function field of $C$ itself and uses the divisor formula at its identified genus (`P.M59770 40–55`). The change from the public span definition to the internal submodule is in `P.M59770 10–14`. The final application of this equivalence is `P.M01366 11`.

### Why the proof uses the inverse map

<!-- passage-translation:start -->
In project-03 the two genus calculations meet in the **original field**
$\Omega=L$. In [the forward implication](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L40-L50)
(`w246724`, `P.M59770 34–44`), the hypothesis `gen` already gives the
divisor formula on $\Omega$ at genus $g$. The curve $C$ comes with
$e:k(C)\simeq\Omega$ and [the two-chart dimension formula](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34)
on $k(C)$ at genus $g_C$ (`P.M78056 26–28`).

The [first clause of transport](../Edition/P/Curves/F/FunctionFieldValuationsAndGenusCriteria.lean#L156-L157)
(`v652689`, `P.M12134 150–151`) takes an isomorphism $K\to K'$ and a
formula on $K'$ and returns the formula on $K$. Hence line 41 uses
`e.symm` to obtain the chart formula on $\Omega$ at $g_C$. Line 42
extracts the one-variable function field hypothesis from it.

Write $g_{\rm div}(\Omega)$ for the genus chosen using divisors.
The last component at line 44 now reads

$$
2\le g=g_{\rm div}(\Omega)=g_C.
$$

* [`plane_model_genus_iff`](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L16-L20)
  (`w141246`, `P.M59770 10–14`) rewrites the span in `gen` using
  `span_eq`. The functions satisfying the valuation bounds already form
  a submodule. [Uniqueness](../Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean#L163-L169)
  (`P.M09545 158–164`) then gives the first equality.
* [The chart comparison](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L17-L52)
  (`w123913` and `w985665`, `P.M07611 11–46`) gives the second equality
  from the transported formula.

[Lines 45–55](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L51-L61)
of `P.M59770` finish the coordinate check and the converse. Surjectivity
of $e^{-1}$ shows that $e^{-1}x,e^{-1}y$ generate $k(C)$. Applying $e$
to the polynomial evaluated there gives $G(x,y)=0$, so injectivity gives
the new relation. In reverse, take $\Omega=k(C)$ from the start and
rewrite the divisor genus by the same chart comparison.
<!-- passage-translation:end -->

### A genus-two example with one pole

To see why the pole **multiplicity** matters, take $y^2=x^5-1$ over
$k=\overline{\mathbb Q}$ and choose $\varphi=x$. Here $r=2$ since
$x^5-1$ has simple roots and cannot be a square in $k(x)$.
We can compute [`polePowerSpace`](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L20)
from its two integrality tests (`P.M37681 13–14`) and read the genus from
[the dimension formula](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L22-L24)
(`P.M37681 16–18`).

On the second chart put $u=1/x$ and $w=y/x^3$, so $w^2=u-u^6$.
Both charts are smooth since the polynomials on the right are squarefree.
Their coordinate rings are therefore integrally closed, and each is finite
over its parameter ring. The first test says $f=A(x)+B(x)y$ for polynomials
$A,B$. The second asks that

$$
f/x^m=u^m A(1/u)+u^{m-3}B(1/u)w
$$

belong to $k[u]\oplus k[u]w$. For $m\ge3$ this gives exactly
$\deg A\le m$ and $\deg B\le m-3$. At $m=3$ a basis is
$1,x,x^2,x^3,y$.

Now read the same bounds from the divisor. Above $u=0$ there is a single
point $P$, with local parameter $w$. Since $w^2=u(1-u^5)$, the order of
$u$ is two. Thus $x$ and $y$ have pole orders two and five, respectively,
and $D_m=2mP$. The monomials $x^i$ and $x^j y$ have orders of pole
$2i$ and $2j+5$. Their different parities prevent cancellation, so the
cutoff $2m$ gives exactly the same basis as the two chart tests.

For every $m\ge3$ the dimension is $(m+1)+(m-2)=2m-1$. Comparing with
$2m+1-g$ gives $g=2$. This is why
[`genus_eq_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L20-L52) (`P.M07611 14–46`)
can compare the genera using just the divisors $m(\varphi)_\infty$ once
both eventual dimension formulas are available. Its hypothesis covers every
nonconstant parameter, but the comparison needs only one.

## How the arithmetic bound uses the genus

The [plane curve guide](MordellPlaneCurves.md) develops the related project 11 argument. In project 03, `P.M12426 8–11` assembles the change of model. Its precise output is `P.M24014 118–123`. The key condition on a covering parameter $t$ of degree $N$ and a generator $s$ appears at `P.M24014 18–22` and `P.M24014 76–79`. The poles of $t$ are simple. At a finite ramification point of index $e$, $ds/dt$ has pole order $e-1$.

The divisor $\operatorname{div}(dt)+2(t)_\infty$ has degree $2g-2+2N>2N$ and is supported over finite branch values (`P.M02308 60–87`). Adding a suitable integer to $ds/dt$ prevents zeroes on other sheets from cancelling these poles in the norm (`P.M02308 128–146`). Summing the resulting divisibility bounds forces every denominator of the norm to have degree greater than $2N$ (`P.M02308 248–255`). This is the strict margin that enters the common-divisor condition of `P.M40876 26–32`.

### Why the added integer cannot cancel a ramified pole

Write $x=l+ds/dt$ for the [derivation taking $t$ to $1$](../Edition/P/Arithmetic/P/PlaneModelHeightReductionFramework.lean#L18-L19).
There are two operations at a place $Q$. Lean uses `Q.ev` to evaluate a function
at $Q$ and `Q.1` for its multiplicative valuation, written $|·|_Q$ below.
We need the first to choose $l$ and the second to measure poles.

For every $b\in S$ there are at most $N$ places over $b$.
[Exclude the values](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L134-L143)
$-\operatorname{ev}_Q(ds/dt)$ at these places. This removes at most $|S|N$
choices from $0,\ldots,|S|N$, so some integer $l$ remains. If $|x|_Q<1$
over $S$, then $\operatorname{ev}_Q(ds/dt)=-l$, which would exclude $l$.
Thus [$x$ has no zero over $S$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L145-L154).

Now let $e=\operatorname{ord}_Q(t-b)\ge2$. The hypotheses give
[$b\in S$ and $|ds/dt|_Q=\exp(e-1)>1$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L97-L106).
Every constant $l$ has $|l|_Q\le1$. Since the two sizes differ, the
ultrametric inequality gives $|x|_Q=|ds/dt|_Q$. In particular
[$x\ne0$ and $\operatorname{ord}_Q(x)=-(e-1)$](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L155-L166)
for **every** choice of $l$ at such a place.

[When summing the orders in a fiber](../Edition/P/Arithmetic/S/ShiftedDerivativeNormDenominator.lean#L193-L203),
each ramified place contributes $-(e-1)$. At an unramified place over
$S$ the chosen $l$ guarantees an order at most zero. This is all the
degree bound needs, since no positive term can offset a ramified pole.

The transformed polynomial $F(U,V,Z)$ has degree $2\le N\le\delta$ in $Z$ and weight $a=28\delta^9$. Write $\Sigma$ for the sum of its coefficient heights and the heights of the auxiliary data in `P.M24014 121`. Set $C_0=(\delta d+2)^{200}(H+1)$. Then $\Sigma\le C_0$. For each original coordinate, either $h(P_j)\le C_0$ already or there are $s_0,t_0\in K$ with $F(1,t_0,s_0)=0$ and

$$
h(P_j)\le(\delta+2)^6(H+1+h(t_0)).
$$

The second case uses the estimate with $Y=15aNd$ from `P.M92723 8–9` and `P.M97649 7–11`,

$$
h(t_0)\le Y^{16\cdot10^7d}(1+\Sigma+\log|\operatorname{disc}K|)
+Y^{31\cdot10^{14}d}.
$$

Its proof at `P.M73700 83–105` uses the contradiction in `P.M73700 38–62`. A height above the threshold produces integral coordinates. A prime and $d$ maps into Witt vectors force vanishing on a specified polynomial space (`P.M56484 123–138`). The local witnesses yield an element contradicting this vanishing.

Finally `P.M87023 9–33` proves $Y\le(15\delta d)^{10}$ and reserves powers for both height transfers. In particular $10(16\cdot10^7d)+402\le2\cdot10^9d$. The two cases finish at `P.M87023 45–50`. The public proof in `Statements.EffectiveMordellProved 13–23` uses this version of `w284285` in namespace `w439130.w180618`. A second theorem of the same short name at `P.M12426 13–17` belongs to a different namespace.

The final step in `Statements.EffectiveMordellDefinitions 25–45` translates the smooth curve structures and applies the geometric-to-divisor implication to the hypothesis of `JointStatement`. The bound stays unchanged.

## Unpacking the final assembly: nine free identifications, then two theorems

The public statement is not proved directly; it is *translated*, and the translation carries no
mathematical content. [`definitions_eq`](../Edition/Statements/EffectiveMordellDefinitions.lean#L18-L28)
is a nine-fold conjunction proved by nine `rfl`s: `absoluteLogHeight = ht`,
`AlgebraicNumbers = AlgNumbers`, `Place = FunctionFieldPlace`, `Genus = Genus2`,
`HasLargeHeight = IrreducibleWithGenusAtLeastTwo`, `Plane = GenusTwoOrMoreCoordinateBound`, and
`formsOn = formsOn2`, `constants = constants2`, `localRing = localRing2`. No height, place, or
genus changes meaning in transit. Only the structure carrying a smooth curve is renamed, by
[`toProofSmoothCurve`/`toStatementSmoothCurve`](../Edition/Statements/EffectiveMordellDefinitions.lean#L30-L39),
which rebuild `SmoothCurve` from the same `X`, `hom`, `smooth`, `proper`, `integral` fields with
`genus2 = genus` (`inverse`); [`model`](../Edition/Statements/EffectiveMordellDefinitions.lean#L42-L47)
then republishes the same `x, y` and the same four clauses under the renamed structure.

The two substantive inputs meet in [`target_matches`](../Edition/Statements/EffectiveMordellProved.lean#L20-L30):
`Statement` (= `Plane ∧ PlaneGenus`, [`Statements/EffectiveMordell`](../Edition/Statements/EffectiveMordell.lean#L106-L107))
is identified by `and_congr` with the conjunction of the *types* of
`EffectiveMordell2.plane_curve_coordinate_height_bound` and `SmoothCurveData.plane_genus_comparison`,
matched by `type_of%` rather than by name — which is why the second theorem of the same short
name in namespace `EffectiveMordell3`, with different exponent bookkeeping, does not interfere.
`published_result` supplies those two theorems, and `row` derives `JointStatement` in one step:
`((h.2 _).2 hG)` sends the geometric hypothesis backwards through `PlaneGenus` to
`HasLargeHeight`, and `h.1` applies the plane bound
([`row`](../Edition/Statements/EffectiveMordellDefinitions.lean#L49-L50)). The genus half is
discharged in one line in [`ShafarevichFinalCorollaries`](../Edition/P/Curves/S/ShafarevichFinalCorollaries.lean#L12-L16):
`plane_genus_comparison := plane_genus_of_curve_comparison effective_height_results`.

## From the plane equation to a one-variable function field

[`function_field_of_plane_equation`](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L22-L38)
proves $\Omega$ is one-variable from the data clauses alone, by contradiction. If $y$ were not
algebraic over $k⟮x⟯$, algebraic independence of $[x]$ (from transcendence of $x$) would promote
via `option_iff_transcendental` to independence of $[x,y]$; then `algebraicIndependent_iff`
applied to $G$ and $G(x,y)=0$ gives $G=0$, contradicting `ne : G ≠ 0` (supplied upstream from
irreducibility). Finiteness is
`adjoin.finiteDimensional` from integrality, and $k⟮x⟯⟮y⟯ = \top$ (by
`adjoin_simple_adjoin_simple`, transported along `restrictScalars`) identifies $\Omega$ with
$k⟮x⟯(y)$. The algebraically-closed-constants clause of
[`IsFunctionField2`](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L18-L25) is proved
inline: the minimal polynomial of an algebraic $a$ has degree one over the algebraically closed
$k$, so `minpoly.mem_range_of_degree_eq_one` puts $a$ in the range of the algebra map
([lines 43–45](../Edition/P/Curves/P/PlaneGenusViaSmoothModels.lean#L43-L45)).

## The two-chart model: what is constructed, and what is bundled as an input

[`Auxiliary3`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L15-L26) is the
glued scheme made explicit: $X$ over $\operatorname{Spec}R$, open immersions $a,b$ from the spectra
of the integral closures of $R[\varphi]$ and $R[\varphi^{-1}]$ covering $X$ (`cover`), compatible
with the structure maps, with intersection the pullback over the join of the chart rings (`meet`).
[`IntegralClosureOverlap`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L73-L76)
says the join is detected by clearing denominators — $f$ is in the join iff $\varphi^n f$ is in
the $\varphi$-chart for some $n$ — and both chart inclusions into the join are open immersions.

The division of labour matters. [`ExistsPresentation`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L78-L84)
(nonemptiness of `Auxiliary3` for $\varphi\ne0$), separatedness, and
`ModelPropernessAndSmoothness` (proper under finiteness of the closures, smooth under smoothness
of the chart rings) are *fields of the bundled input structure*, not lemmas proved in that module.
The output [`SmoothCurveOfIntegralClosureModel`](../Edition/P/Curves/I/IntegralClosureModelsAndCurveGeometry.lean#L92-L94)
is correspondingly conditional: from a glued model it produces a smooth proper geometrically
integral $C$ with $C.X \cong G.X$ over the base, $C.{\rm field}\simeq K$, and an affine pair cover.
[`ReductionOfHeightAndModelInputs`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L81-L86)
chains `ExistsPresentation → SmoothCurveOfIntegralClosureModel → CurveFromFunctionField`, and the
bundled fields [`ExplicitBoundsAndTwoVarietyInputs`](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L177-L194)
export what is used later: `curveFieldComparison` (function field, regular differentials =
valuation-ring definition, Riemann–Roch genus formula, points $\simeq$ rational valuation rings),
`reduction_input`, `transport` (`AlgEquivInvariance`), and `standard`
(`IntegralClosureChartProperties`). The assembly's final tuple is built field by field from these
([lines 281–287](../Edition/P/Curves/C/CurveArithmeticDependencyAssembly.lean#L281-L287)). So
`T.reduction_input` in the comparison proof is a packaged hypothesis proved upstream, not a step
performed there.

The chart package [`IntegralClosureChartProperties`](../Edition/P/Curves/F/FunctionFieldValuationsAndGenusCriteria.lean#L72-L76)
has five clauses: the two closures form a covering affine pair; membership in the
$\varphi$-chart is detected by $\varphi\in W$; the join is the denominator-clearing union;
membership in `polePowerSpace` $k\,\varphi\, m$ is detected valuation-wise by
$W.{\rm valuation}\,f \le \max(1, W.{\rm valuation}\,\varphi)^m$; and the quotient of the
$\varphi$-chart by multiplication by $\varphi$ has dimension $[K:k(\varphi)]$. The fourth clause
is the bridge in the genus comparison; the fifth gives the pole divisor its degree.

To inspect the genus comparison, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M07611
python3 scripts/inventory.py --read . project-03 P.M07611 | cat -n | sed -n '14,46p'
```
