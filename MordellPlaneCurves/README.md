# Effective Mordell for plane curves

For a number field of degree $d$, how large can the coordinates of a point on an irreducible plane curve of genus at least two be? The [published statement](../Edition/Statements/MordellPlaneCurves.lean#L57-L68) bounds the maximum of two logarithmic heights. Its [genus hypothesis](Basic.lean#L73-L78) concerns the function field. The given plane equation may be singular.

**The standalone proof supplies the change of model. It still assumes the arithmetic height bound.** The [final implication](../MordellPlaneCurves.lean#L125-L127) takes just [`ArithmeticHeightProp`](Basic.lean#L161-L177). To trace the original proof by Alpöge, Anonymous and Claude, see the [project 11 guide](../Guides/MordellPlaneCurves.md). Links into `Edition` below show the archived argument in the reading edition. They include steps still missing from the standalone proof.

## Follow one coordinate

Let $G(x,y)=0$, let $\delta$ bound the total degree of $G$, and suppose every coefficient has height at most $H$. Try bounding $x$ first.

1. The [integral model](IntegralModelExistence.lean#L63) gives a function field with a parameter $t$ of degree $N\le\delta$ and a derivation with $\partial t=1$. The [good element construction](GoodElementReduction.lean#L43) finds a generator $s$ over $\overline{\mathbb Q}(t)$ that is integral over $\overline{\mathbb Q}[t]$. At each finite ramified place of index $e$, its derivative has pole order $e-1$. Its other inputs control [finite places](FunctionFieldPlaces.lean#L406), [ramification](ModelRamification.lean#L308) and [polynomial approximation](DiffOpPolyApprox.lean#L726). The [assembly](../MordellPlaneCurves.lean#L108-L120) uses the [local derivative expansion](DerivativeExpansion.lean#L40) twice, once directly and once to [clear poles](PoleClearing.lean#L208).
2. The [genus argument](GenusDerivative.lean#L170) chooses an integer $\ell$ so the norm of $\ell+\partial s$ has no cancellation of the required poles over the branch values. The [denominator degree](GenusDerivative.lean#L408-L415) is at least $2g-2+2N$. For example, $g=2$ and $N=3$ force degree at least eight, strictly above six. For genus one the same calculation would guarantee only six.
3. The [algebraic relation](AlgebraicRelation.lean#L262) gives a monic weighted equation $F(1,t,s)=0$. Its weight is [$a=2\delta(14\delta^8)=28\delta^9$](BranchLocus.lean#L202-L210). After cancelling any common factor of the two norms in [`ModelData`](Basic.lean#L131-L139), the [remaining denominator](ModelAssembly.lean#L485-L502) must still have degree greater than $2N$. This proves the strict common-factor bound needed by the arithmetic argument.
4. Specialize at the point. The [change of model](Basic.lean#L384-L396) gives either $h(x)\le(\delta d+2)^{200}(H+1)$ or a solution $(s_0,t_0)$ of the weighted equation with $h(x)\le(\delta+2)^6(1+H+h(t_0))$. The [coordinate proof](Reduction.lean#L40-L67) uses $15aNd\le(15\delta d)^{10}$ to [transfer the height estimate](Transfer.lean#L67-L78). [Apply it again to $y$](../MordellPlaneCurves.lean#L82-L88) and take the maximum.

## Why two cutoffs matter

Write $X=15aNd$ and let $D$ be [one plus the model heights and the logarithm of the absolute field discriminant](Arith/ModelNormalization.lean#L45-L50). The outstanding estimate is

$$
h(t_0)\le X^{16\cdot10^7d}D + X^{31\cdot10^{14}d}.
$$

The [homogeneous reduction](Arith/WittEmbeddingBridge.lean#L650-L657) from `P.M95459` gives $h(t_0)\le c(a,N,d)(J_0+Q+1)D$ under its model and selection hypotheses. That puts the large cutoff $J_0$ into the coefficient of $D$. The [archived proof](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L119-L154) instead gives $c(a,N,d)(Q+1)D+J_0$. This is why a proof with a single common cutoff would miss the target exponents.

### What the arithmetic files supply

The [five-variable encoding](Arith/WittModelSpecs.lean#L52-L60) imposes $F_0(z_0,z_2,z_1)=0$ and $m_0=z_3z_0+z_4z_2$. Given the required good reductions at a prime, the [single-place theorem](../MordellPlaneCurves.lean#L131-L132) combines [nonvanishing at depth two](Arith/CharPModelCore.lean#L461) with [a construction in Witt coordinates](Arith/SinglePlaceAuxiliary.lean#L568). It supplies a polynomial with nonzero evaluation for each of the $d$ maps to Witt vectors. The [product theorem](Arith/WittEmbeddingBridge.lean#L481-L540) combines them into one polynomial in the prescribed space that still evaluates nontrivially. The [number-field selection condition](Arith/WittEmbeddingBridge.lean#L568-L592) requires every polynomial in that space to vanish. Producing the data for both assertions at the same prime yields the contradiction.

### What remains in the archived route

| Step | Standalone status and source |
| --- | --- |
| Separate the thresholds | [The cutoff reduction](Arith/ExplicitCutoffs.lean#L77-L105) assumes `SplitPreliminarySelectionProp` and `PointwiseTransfer`. The [preliminary bound](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L68-L80) in `P.M10611` lines 62–74 uses [local estimates](../Edition/P/Arithmetic/E/ExplicitGoodPrimeLengthBounds.lean#L26-L44). |
| Pass from integers to a number field | [The cutoff polynomial](Arith/TowerComputability.lean#L89-L96) and its quadratic lower bound are proved. [`NumberFieldBridgeProp`](Arith/WittEmbeddingBridge.lean#L605-L610) still needs the [transfer of vanishing](../Edition/P/ExplicitBounds/A/ArithmeticCodingReduction.lean#L22) from `P.M78569` line 17. The [specialization in P.M10611 lines 82–111](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L88-L117) uses five variables, two relations, depth two and one step. |
| Produce the integral data at large height | [Integral clearing](Arith/IntegralClearing.lean#L962-L976) assumes a normalized equation and $w(t')\le2$ at all infinite places. The [split construction](../Edition/P/ExplicitBounds/C/CurveTransferParametersAndStatements.lean#L32-L67) needs to start from $h(t_0)>c(a,N,d)(Q+1)D$ and $J_0\le h(t_0)$. Its [proof](../Edition/P/ExplicitBounds/P/PackagedCurveBoundProof.lean#L14) in `P.M72736` uses the [model estimates](../Edition/P/ExplicitBounds/L/LargeHeightIntegralCurveReduction.lean#L28) from `P.M21353`. |
| Fit the exponents | The archive bounds the [enlarged cutoff](../Edition/P/ExplicitBounds/C/CurveInstanceSizePowerBounds.lean#L63) by $X^{36}$ and the [model multiplier](../Edition/P/ExplicitBounds/C/CurveHeightMultiplierPowerBound.lean#L155) by $X^{40}$. [The final calculation](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L156-L204) uses these and the separate thresholds to obtain `ArithmeticHeightProp`. |

## Two other consequences

The [superelliptic reduction](Arith/CurveModelReductions.lean#L74) sends $s^N=f(t)$ for squarefree $f$ of degree $m$ to a weighted model with height factor $m+2$. It requires $N\ge2$, $a(N-1)\ge3$ and $aN\in\{m,m+1\}$. The [smooth plane reduction](Arith/CurveModelReductions.lean#L468) handles smooth ternary forms of degree $N\ge4$ with factor $100(N+1)^6$. These are separate model reductions. Their [height corollaries](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L220-L254) use the same arithmetic estimate as the plane-curve proof.

## What the checker compares

[Run the checker](../CONTRIBUTING.md#report-what-you-checked) with project 11 archive parts 10 and 11. It compares the public statement and the geometric assembly, checks record fields in both directions before sharing record types, and tests selected model and Witt predicates against source extracts. The [arithmetic table](../data/mordell-arithmetic.tsv) covers 159 named declarations of eight modules, including private helpers. The remaining comparisons cover selected statements and proof applications. The axiom audit can also run without the archives. A successful replay checks the implication with its arithmetic hypothesis intact.
