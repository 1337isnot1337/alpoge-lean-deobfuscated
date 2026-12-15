# Effective Mordell for plane curves

For a number field of degree $d$, how large can the coordinates of a point on an irreducible plane curve of genus at least two be? The [published statement](../Edition/Statements/MordellPlaneCurves.lean#L57-L68) bounds the maximum of two logarithmic heights. Its [genus hypothesis](Basic.lean#L73-L78) concerns the function field. The given plane equation may be singular.

**The remaining input is a prime-selection estimate with two cutoffs.** The [plane-curve theorem](../MordellPlaneCurves.lean#L161-L164) now follows from [SplitPreliminarySelectionProp](Arith/ExplicitCutoffs.lean#L77-L83). The geometry and the reduction from prime selection to the arithmetic height estimate are proved here. For the original proof by Alpöge, Anonymous and Claude, see the [project 11 guide](../Guides/MordellPlaneCurves.md).

## Follow one coordinate

Let $G(x,y)=0$, let $\delta$ bound the total degree of $G$, and suppose every coefficient has height at most $H$. Try bounding $x$ first.

1. The [integral model](IntegralModelExistence.lean#L63) gives a function field with a parameter $t$ of degree $N\le\delta$ and a derivation with $\partial t=1$. The [good element construction](GoodElementReduction.lean#L43) finds a generator $s$ over $\overline{\mathbb Q}(t)$ that is integral over $\overline{\mathbb Q}[t]$. At each finite ramified place of index $e$, its derivative has pole order $e-1$. Its other inputs control [finite places](FunctionFieldPlaces.lean#L406), [ramification](ModelRamification.lean#L308) and [polynomial approximation](DiffOpPolyApprox.lean#L726). The [assembly](../MordellPlaneCurves.lean#L111-L123) uses the [local derivative expansion](DerivativeExpansion.lean#L40) twice, once directly and once to [clear poles](PoleClearing.lean#L208).
2. The [genus argument](GenusDerivative.lean#L170) chooses an integer $\ell$ so the norm of $\ell+\partial s$ has no cancellation of the required poles over the branch values. The [denominator degree](GenusDerivative.lean#L408-L415) is at least $2g-2+2N$. For example, $g=2$ and $N=3$ force degree at least eight, strictly above six. For genus one the same calculation would guarantee only six.
3. The [algebraic relation](AlgebraicRelation.lean#L262) gives a monic weighted equation $F(1,t,s)=0$. Its weight is [$a=2\delta(14\delta^8)=28\delta^9$](BranchLocus.lean#L202-L210). After cancelling any common factor of the two norms in [`ModelData`](Basic.lean#L131-L139), the [remaining denominator](ModelAssembly.lean#L485-L502) must still have degree greater than $2N$. This proves the strict common-factor bound needed by the arithmetic argument.
4. Specialize at the point. The [change of model](Basic.lean#L384-L396) gives either $h(x)\le(\delta d+2)^{200}(H+1)$ or a solution $(s_0,t_0)$ of the weighted equation with $h(x)\le(\delta+2)^6(1+H+h(t_0))$. The [coordinate proof](Reduction.lean#L40-L67) uses $15aNd\le(15\delta d)^{10}$ to [transfer the height estimate](Transfer.lean#L67-L78). [Apply it again to $y$](../MordellPlaneCurves.lean#L85-L91) and take the maximum.

## Why two cutoffs matter

Write $X=15aNd$ and let $D$ be [one plus the model heights and the logarithm of the absolute field discriminant](Arith/ModelNormalization.lean#L45-L50). The arithmetic estimate we need is

$$
h(t_0)\le X^{16\cdot10^7d}D + X^{31\cdot10^{14}d}.
$$

The [homogeneous reduction](Arith/WittEmbeddingBridge.lean#L650-L657) from `P.M95459` gives $h(t_0)\le c(a,N,d)(J_0+Q+1)D$ under its model and selection hypotheses. That puts the large cutoff $J_0$ into the coefficient of $D$. The [archived proof](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L119-L154) instead gives $c(a,N,d)(Q+1)D+J_0$. This is why a proof with a single common cutoff would miss the target exponents.

### What the arithmetic files supply

The [five-variable encoding](Arith/WittModelSpecs.lean#L52-L60) imposes $F_0(z_0,z_2,z_1)=0$ and $m_0=z_3z_0+z_4z_2$. Given the required good reductions at a prime, the [single-place theorem](../MordellPlaneCurves.lean#L134-L135) combines [nonvanishing at depth two](Arith/CharPModelCore.lean#L461) with [a construction in Witt coordinates](Arith/SinglePlaceAuxiliary.lean#L568). It supplies a polynomial with nonzero evaluation for each of the $d$ maps to Witt vectors. The [product theorem](Arith/WittEmbeddingBridge.lean#L481-L540) combines them into one polynomial in the prescribed space that still evaluates nontrivially. The [number-field selection condition](Arith/WittEmbeddingBridge.lean#L568-L592) requires every polynomial in that space to vanish. Producing the data for both assertions at the same prime yields the contradiction.

### How the two bounds enter the proof

1. **Select a prime.** The [split hypothesis](Arith/ExplicitCutoffs.lean#L77-L83) lets the lower threshold on the height use the larger cutoff. The penalty in the height inequality uses the smaller multiplier. [Pointwise transfer](../RationalAbc/UniformTransfer/Assembly.lean) converts the enlarged instance back to a selection problem over the integers.
2. **Move to the number field.** Write the variables in a power basis, encode their norms by [integer polynomials](Arith/NumberFieldPrimeBridge.lean#L226-L239) and exclude primes dividing the denominators. The [bridge](Arith/NumberFieldPrimeBridge.lean#L697-L725) transfers the vanishing condition. The [application](Arith/ArithmeticAssembly.lean#L386-L401) specializes to five variables, two relations, depth two and one step.
3. **Use the height dichotomy.** The [integral model construction](Arith/NumberFieldBridge.lean#L597-L609) gives either a height bound or a witness. The [good-prime estimates](../MordellPlaneCurves.lean#L139-L142) preserve the data needed by the two vanishing arguments. In the witness case the nonzero product above contradicts vanishing at the selected prime.
4. **Keep the large term additive.** The [resulting inequality](Arith/ArithmeticAssembly.lean#L427-L437) has the form $h(t_0)\le c(Q+1)D+J_0$. The [multiplier estimate](Arith/ExponentAccounting.lean#L363) gives $c\le X^{40}$. The [cutoff estimates](Arith/ExponentAccounting.lean#L438) control the size of the enlarged problem. [Combining the bounds](Arith/ArithmeticAssembly.lean#L496-L544) gives the stated exponents.

The [final arithmetic implication](../MordellPlaneCurves.lean#L148-L155) supplies the bridge, the witness reduction and the pointwise transfer. The remaining split selection hypothesis corresponds to [P.M10611, lines 62–74](../Edition/P/ExplicitBounds/E/EffectiveCurveHeightBoundAssembly.lean#L68-L80). Applying a bound with the larger threshold in both places would lose the required coefficient of $D$.

## Two other consequences

The [superelliptic reduction](Arith/CurveModelReductions.lean#L74) sends $s^N=f(t)$ for squarefree $f$ of degree $m$ to a weighted model with height factor $m+2$. It requires $N\ge2$, $a(N-1)\ge3$ and $aN\in\{m,m+1\}$. The [smooth plane reduction](Arith/CurveModelReductions.lean#L468) handles smooth ternary forms of degree $N\ge4$ with factor $100(N+1)^6$. [Both height corollaries](../MordellPlaneCurves.lean#L166-L180) depend on the same split selection estimate.

## What the checker compares

[Run the checker](../CONTRIBUTING.md#report-what-you-checked) with project 11 archive parts 10 and 11. It compares the public statement and the geometric assembly, checks record fields in both directions before sharing record types, and tests model and Witt predicates, both corollaries and the split selection interface against source extracts. The [arithmetic table](../data/mordell-arithmetic.tsv) covers 159 named declarations of eight modules, including private helpers. The remaining comparisons cover selected statements and proof applications. The axiom audit can also run without the archives. A successful replay checks the implication with its arithmetic hypothesis intact.
