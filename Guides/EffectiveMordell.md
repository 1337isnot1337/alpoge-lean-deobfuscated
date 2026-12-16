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

See the line-anchored passage translation below for both steps read in full.

### Line-anchored passage translation: changing the definition and transporting along `e`

<!-- passage-translation:start -->
Two short steps in `P.M59770` (project-02) connect the public genus statement
to the model. `w141246` (lines 10–14) reconciles two definitions of the
divisor space. The forward direction of `w246724` (lines 34–51, read here at
40–47) transports the genus along the model isomorphism `e`. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-02, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-02 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w141246` | `P.M59770:10–14` | `theorem w141246 (g : ℕ) : w845435.w541206 Ω g ↔ w563048.V.w541206 w340002 Ω g` | public span definition iff internal divisor-space definition |
| `w246724` | `P.M59770:34–55` | `theorem w246724 (T : w798481) : w878431` | plane genus via smooth models, both directions |
| `w878431` | `P.M59770:7–8` | `def w878431 : Prop := ∀ G, w650212 G ↔ Irreducible G ∧ ∃ C x y, Transcendental x ∧ k⟮x,y⟯ = ⊤ ∧ aeval ![x,y] G = 0 ∧ 2 ≤ C.w236986` | the public plane-genus statement |

#### The definition change (`P.M59770:10–14`)

`w141246` is proved by `exists_congr` and `forall₂_congr` over the divisor
parameter (line 11). For each divisor `D` it rewrites the public span
`span k {f | ∀ v, v.1 f ≤ exp (D v)}` as the internal submodule
`w169090 D` using that submodule's own `span_eq` lemma (lines 12–13), then
closes by `rfl` (line 14). So the two definitions differ only in how the
divisor space is presented. The internal definition is the one `w985665`
computes with. No dimension formula is used in this step.

#### Transport along `e` (`P.M59770:40–47`)

Forward direction. Given `⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩` (line
36), the model existence theorem applied through `T.w101694` returns the
curve `C` and isomorphism `e` (line 40). The dimension formula `gen` for `Ω`
at genus `g` is transported along `e.symm` by `T.transport` (line 41), giving
the formula for `C.field`, and `w123913` extracts the chart genus data
(line 42). The conclusion assembles `⟨C, e.symm x, e.symm y, ...⟩` (line
43). Generation (lines 45–47): applying `congrArg (IntermediateField.map
e.symm)` to `top : k⟮x, y⟯ = ⊤`, rewriting with `adjoin_map` and
`AlgHom.fieldRange_eq_map`, gives generation for the new coordinates since
`e.symm` is surjective (`AlgHom.fieldRange_eq_top`). Transcendence of
`e.symm x` is at line 43 (`tr` transported along `e`). The genus inequality
is the last component at line 44: `two` transported through
`((w141246 g).1 gen).eq.trans (w985665 T.standard h)`, identifying the public
genus `g` with the chart genus of `C`. The relation for the new coordinates
is lines 48–51, outside the range read here in detail but visible in the
file: composing `e` with evaluation at the new coordinates recovers
evaluation at the old ones, and `zero` gives `aeval ![e.symm x, e.symm y] G = 0`.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- `T.transport`, `T.w101694`, `T.w395860`, `T.standard` (the model package
  `T : w798481` and its transport of dimension formulas along `e`).
- `w985665` (chart genus equals Riemann-Roch genus, itself at
  `P.M07611:14–46`) and `w123913` (data extraction at `P.M59770:42`).
- The finiteness package `fn` (`w199692`) at `P.M59770:37–39`, including
  `w051918`. Used at its type only.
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

To inspect the genus comparison, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 using the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M07611
python3 scripts/inventory.py --read . project-03 P.M07611 | cat -n | sed -n '14,46p'
```
