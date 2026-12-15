# Lifting constraints and measuring the surviving box

A lattice expression starts from two kinds of constraints, weights and
translated thresholds. The local estimate needs to know where each one
lands on the grid and how much length can be lost. [LiftWordBounds](LiftWordBounds.lean)
then combines these estimates over joins and meets.

## Weights

In [LiftWeightBounds](LiftWeightBounds.lean), project 11 P.M83101, a sample
has a pair of coordinates at each index β. Write the pair as (x, u) and
put y = A + Δ − x. Inside the truncated strip we have

```text
A ≤ x + u < A + Δ,     hence     y − Δ ≤ u < y.
```

The lift puts the normalized grid coordinate q within 3 of y. In
particular q − (3 + Δ) ≤ u and u − 3 ≤ q. These two inequalities
explain the different losses in the two directions.

Let b be the number of grid coordinates. The scale ensures that
b(3 + Δ) ≤ eN. The tail in the outer region consists of points where
some pair sum reaches A + Δ or the sum of second coordinates reaches N.
Inside the strip only the second alternative is possible.

- If the total grid weight is at least (1 + e)N, every nearby sample
  in the strip has total second coordinate at least N. This grid block
  lies in the lifted tail.
- If a grid block comes from the tail, its total weight is at least
  N − 3b, hence at least (1 − e)N.
- For weights between zero and one, multiplying u − 3 ≤ q by a weight
  costs at most 3 per coordinate. A half-space at γN therefore gives
  a grid weight at least (γ − e)N, with the lifted tail as a second
  possibility.

These are the inclusions used in P.M57609, lines 51–55.

## Translated thresholds

In [LiftThresholdBounds](LiftThresholdBounds.lean), P.M16142, take the
nonempty set U of coordinates over the selected slots. Write
c = |U| A − θN. The symmetry translating the half-space preserves length,
the outer region and the part discarded outside the strip. Subtracting
the discarded length reduces the comparison to Gaussian mass in the strip,
with the length tolerance retained.

Compare the half-spaces cut at c and at c + 9|U|. The deeper one maps
inside the required grid region. Indeed, the grid constraint uses
q − Δ + 6. The lift gives q ≤ y + 3, so

```text
q − Δ + 6 ≤ A + 9 − x.
```

Summing over U proves the inclusion. The polynomial representing the
translation has constant coefficient one. [GridShifts](GridShifts.lean)
makes its action a unit, so the image of this region has the same length.

The uncovered part is contained in a slab of width 9|U|. Its mass is
at most (2/5)·9|U|/σ. One length comparison costs η = 1/(4σ) and a join
costs 2η. Since |U| ≤ b, the total error is bounded by

```text
(2/5)·9|U|/σ + 3η ≤ ((18/5)b + 3/4)/σ.
```

This is the threshold input in P.M57609, lines 56–58. The
[declaration map](../data/local-bounds.tsv) pairs the original statements
with the corresponding proofs, including the private lemmas.

## The box outside the kernel

The lower bound needs a part of the box that survives the product of all
the coordinate shifts. There are b coordinates. Put h = ⌈N⌉. For a set I
of already shifted coordinates, let H be the grid box with weight intervals
[Δ + 3, 2Δ + 3), translated by h in the coordinates of I. Take β outside I.

The [assembly](LocalEstimate.lean) supplies the scale and lift-length
bounds for the one-coordinate argument. The product estimate uses the
scale and Gaussian box bounds together with the one-coordinate result.

### One fresh coordinate

[CoordinateKernel](CoordinateKernel.lean) follows P.M28370. Write g for
the β-shift raised to the power p to the level of β. One application of g
increases the normalized weight at β by 1. Let V be the part of H killed
by gʰ. The grid supplies a polynomial f with f(0) = 1.

Why is projecting f(g)V back onto H enough to estimate the length of V?
Extend H upwards in the β direction and call the overflow U. Both U and
H ∪ U are stable under g. If the projection kills f(g)v for v in V, then
f(g)v lies in U. Bézout gives polynomials r and s with

```text
r(X) f(X) + s(X) Xʰ = 1.
```

Apply this identity at g. The second term kills v, so v belongs to U as
well as H. Their disjointness forces v = 0. This is the length equality
in `length_project_aeval_eq`.

Now split W = f(g)V at the lifted cut. Projection preserves the cut because
the lift is graded. The two contributions are bounded separately.

* In `hTailLoss`, the length of W lost at the cut is at most the mass of
  the event that some second coordinate is at least R, plus 1/(4σ).
  Here [R = σ²](../RationalAbc/LocalEstimate/Parameters.lean#L24-L36).
* In `hGaussian`, the length of the cut inside H is at most the mass of
  the wider box with intervals [Δ, 2Δ + 6], times exp(−(a − 1)²/4),
  plus 1/(4σ). The wider intervals account for the error of 3 in the lift.

Comparing the kernels of the projection on W and on its intersection
with the cut adds these estimates, giving P.M57609 lines 63–68.

### All coordinates

[BoxKernel](BoxKernel.lean) follows P.M43350. The inner box with intervals
[Δ + 6, 2Δ) lifts into the starting grid box, giving length at least v.
The [Gaussian box bounds](../RationalAbc/LocalEstimate/Gaussian.md) give
mass at most 3v for each wider box and at most 1/σ for the tail.

The induction in `kernel_and_image_of_product` keeps track of the image as
well as the kernel. For a list with no repetitions, the tail acts first.
The image of that product lies in the box with the tail coordinates
already shifted. The head is therefore a fresh coordinate, where the
same estimate applies. Adding the b losses gives

```text
b · (3v · exp(−(a − 1)²/4) + 1/σ + 1/(2σ)) ≤ v/2 + 3b/(2σ).
```

The size hypothesis `S.sizes.tail.2` gives 6b ≤ exp((a − 1)²/4), and v is at least
twice the required main term. Subtracting the loss gives
`massLowerBound dep n a e − 3b/(2σ)` as a lower bound on the length
outside the product kernel, as required in P.M57609 lines 69–70.

## Bounds on relative length

For two subspaces A and B, put

```text
rel(A, B) = length(A) − length(A ⊓ B).
```

This measures how much of A is missing from B. The order matters. The
two estimates below concern different hypotheses and different choices
of B. They become inputs to the same local comparison.

### Upper bound from a translated span

[RelativeUpperBound](RelativeUpperBound.lean), P.M76110, takes A to be
a threshold at z on T′ with parameter x′. The comparison B is the join
of the thresholds at the points in a nonempty list, on T ⊆ T′ with
parameter x + x′ + e. Common vanishing at the listed points implies
vanishing at z on the specified polynomial space.

[TranslatedSpan](TranslatedSpan.lean) turns this implication into a
decomposition. For a translated term, the multiplier has indicator
weight at most xN. A grid shift adds precisely this monomial weight.
Restricting the sum to T and allowing eN for the offsets places its
image in the corresponding relaxed threshold. The remainder has weight
at least (1 + e)N, so its image lies in the lifted tail. Every threshold
in the join contains that tail.

Thus the lifted grid atom at z is below the grid join. On the right only
an inclusion into the lift of B is used. There is no error per point.
The threshold error on the left and the lift comparison give the following
bound. The last inequality uses b ≥ 1.

```text
rel(A, B) ≤ ((18/5)b + 3/4)/σ + 1/(4σ) ≤ 5b/σ.
```

### Lower bound from the surviving box

[RelativeLowerBound](RelativeLowerBound.lean), P.M68730, compares the
threshold at z on T, with parameter x ≥ e, to the evaluation of an
admissible word K. Let H denote the grid box, f the operator for the
translation at z, C the grid evaluation of K, and U = H ⊓ f⁻¹(C).

The [low-weight projection argument](LowWeightProjection.lean) uses
the polynomial hypothesis for the relaxed word. All the requisite
coefficients vanish on U. The shortness property of the
[coefficient projections](CoefficientProjections.md) then bounds the
length of U by the length inside the product kernel.

The maps on H and U have the same kernel. Subtracting their image and
kernel formulas gives

```text
length(H) − length(U) ≤ rel(f(H), C).
```

For the shifted box f(H), each summand in the threshold test is at most
Δ + 9. The scale conditions give b(Δ + 9) ≤ eN ≤ xN, so the box lies
in the lifted threshold. The relative triangle inequality allows C to be
replaced by the lift of the original word, at cost 5b/σ per leaf.
The box loss 3b/(2σ) and one lift tolerance 1/(4σ) together cost at
most another 5b/σ. This leaves the lower bound

```text
massLowerBound dep n a e − (leafCount K + 1) · 5b/σ.
```

The exact hypotheses and conclusions are P.M57609 lines 82–90.

## Tracing cells to the grid

[CellTrace](CellTrace.lean) follows P.M55470. Let M be the cell of the
outer region and K the cell of its discarded part. To trace a subspace S,
intersect it with M, add K and pass to the quotient M/K.

The [trace theorem](CellTrace.lean#L121) starts with a grading G on M/K.
For each set H of grid indices, the span of its blocks is assumed to equal
the trace of the cell labelled by H. The task is to show that the trace
of S splits according to this grading.

A measurable set E gives a projection e(E). It preserves M and K because
both split over E and its complement. Its induced operator on M/K has
image equal to the trace of the cell of E intersected with the outer
region. The proof now has to identify this operator with a grid projection.

For a sample with first coordinates x, the integer label at β is

```text
⌊(A + Δ) pᴰ⌋ − ⌊x(β) pᴰ⌋.
```

The truncated strip requires u(β) ≥ 0 as well as x(β) + u(β) < A + Δ
(P.M31764, line 39). Thus x(β) ≤ A + Δ, so all labels are natural numbers.
Fix a grid index i. Take E to be the samples labelled i and F the samples
with another natural label. A sample in the outer region outside E may
have a negative label. In that case it belongs to the discarded region.
Consequently the image for E lies in the i block, and the image for Eᶜ
lies in the complementary blocks after passing to M/K.

Write q for the induced projection of E and π for the grid projection
at i. The complementary projections are 1 − q and 1 − π. The two image
inclusions give π(1 − q) = 0 and (1 − π)q = 0. Hence π = πq = q.
A subspace that splits over every measurable cell has trace stable
under every π, which is the grading required by P.M57609 lines 17–20.

## From floor labels to an approximate lift

[ApproximateLifts](ApproximateLifts.lean), P.M73290, composes the trace
of each subspace with a finite grid lift. Its scale s is chosen before
the space and before the approximation. For fixed approximation parameter
c and tolerance η > 0, use the scale for c + 1. Eventually D is large
enough that s + 1 ≤ pᴰ and c ≤ pᴰ.

### Comparing the two grids

At a coordinate β of level j, put q = pᴰ. The first grid has label h,
the difference of the two floors above. The second grid has label d.
The hypotheses give

```text
|q y − h| < 1,             |h pʲ − d| ≤ s.
```

The first inequality follows by subtracting two fractional parts.
For the second, divide by pʲ and use pʲ ≥ 1. Dividing both estimates
by q gives |y − d/(q pʲ)| ≤ 2. This comparison works in both directions.
Every block is supported over its radius-two neighborhood, and a lifted
cell lies in the range of the blocks within two of some sample in it.
If a block is too far out, that neighborhood is empty and the block is zero.

For a translated threshold only the upper bound on h is needed. Here
s + 1 ≤ q gives y ≤ d/(q pʲ) + 1. With the margin of 3 in the threshold
hypothesis this leaves a spare unit per selected coordinate. A nonempty
selection therefore pays for c/q ≤ 1. The empty selection is handled
separately using the top subspace.

### Length and grading

The finite lift changes a trace of length t to a length between t and
(1 + η)t. The trace length is at most one since the original measure
is a probability measure. The multiplicative error is thus at most η
in absolute length. Finally [CellTrace](CellTrace.lean) supplies grading
on the first grid, and the finite lift preserves it on the second.
The resulting package is the input of P.M57609 lines 21–23.

## One scale before choosing the grid

[UniformLiftScale](UniformLiftScale.lean), P.M75652, supplies the scale
used in the [approximate lift](#from-floor-labels-to-an-approximate-lift).
Fix p, the finite set of coordinates B, the levels j, the displacement
c and a tolerance η > 0. For side bounds s, let F(s) consist of the
multi-indices whose weight in each coordinate β is at most s β.
Write r β = c · p^(j β).

The [growth estimate](../RationalAbc/LocalEstimate/BoxGrowth.lean) in
P.M89446, lines 230–280, gives some s with

```text
|F(s + r)| ≤ (1 + η) · |F(s)|.
```

Indeed, along the boxes with sides i · r the cardinality is bounded
by a polynomial in i. If each step grew by a factor greater than
1 + η, the nonempty initial box would give exponential growth.
Take the supremum of the enlarged sides s β + r β over B. This is a
single natural number, chosen before the space M and its cell grid.
It also makes sense when B is empty.

For example, with one slot, p = 3, j = 1 and c = 1, the two exponents
satisfy a + 3b ≤ s. At s = 12 the five choices of b give
13 + 10 + 7 + 4 + 1 = 35 points. Increasing s by r = 3 gives 51 points.
Thus s = 12 works for η = 1/2, since 51 ≤ (3/2) · 35.

For any such M and grid, represent the action on a subspace of the
coefficient families indexed by F(s + r). It contains every family
supported in the smaller box F(s). Before normalization these two
facts give the length bounds

```text
|F(s)| · length(S) ≤ length(S^F(s+r) ⊓ C) ≤ |F(s + r)| · length(S),
```

where C is the representing subspace. Divide by |F(s)|, which is
positive since the zero multi-index belongs to F(s). The lifted
length lies between length(S) and (1 + η) · length(S). A graded
subspace stays graded because each coefficient of a projected vector
comes from projecting a coefficient onto a set of original labels.
The common bound on the sides controls both support inclusions and
the translated blocks.

### From simplex volumes to counts

The earlier estimates in P.M89446 apply to points in an orthant with
∑ xᵢ < N and ∑ τᵢ xᵢ ≤ c. A grid point has coordinates aᵢ / wᵢ
with aᵢ a natural number and wᵢ ≥ 1. Put a half-open box of width
1 / wᵢ in each direction at every such point inside the cut simplex.
The boxes are disjoint. Rounding down shows that their union covers
the simplex when every τᵢ ≥ 0. If also τᵢ ≤ 1, the union fits inside
the simplex obtained by increasing both cutoffs by the dimension.
Multiplying both volume bounds by ∏ wᵢ gives a lower and an upper
bound for the number of points.

A second estimate controls the volume added by increasing the two
cutoffs by t with 0 ≤ t ≤ N. Translate along a coordinate with
τᵢ ≥ 1/2. A translation of size 2t leaves at most a boundary strip
of that thickness. An inscribed cube compares its volume with the
volume of the uncut simplex. The existence of the Witt degree box
above uses the polynomial counting argument independently of these
volume estimates.

## Coarsening the grid

[CellRepresentation](CellRepresentation.lean), P.M72799, starts with
the approximate lift at precision D. Its fine labels are vectors d of
natural numbers. Group the projections by the coordinatewise quotient

```text
q(d) = d / pᴰ.
```

The projection for a coarse label t is the sum over its fiber. A subspace
stable under each fine projection stays stable under this sum. The key
identity for shifts is exact, including at the edge of a fiber,

```text
q(d + pᴰ · s) = q(d) + s.
```

Thus a homogeneous shift by pᴰ · s on the fine grid becomes a shift by s.
Rounding loses at most one in a rescaled coordinate, so the neighborhood
radius increases from two to three. The underlying lift and its length
bounds are unchanged.

### Two uses of the prime bound

Write m for the number of Witt coordinates. Each nonzero fine block is
bounded in every rescaled coordinate by R + Δ + 2. The assumption
m · (R + Δ + 2) < p has two consequences.

1. Fixing a coordinate β gives m ≥ 1. A shift whose β component is at
   least p^(D + level(β) + 1) can only hit zero blocks. This is the
   coefficient cutoff for the Witt lift in P.M91836.
2. The sum of all rescaled coordinates on a nonzero block is less than
   p. Every shift in the error of the point identity has total rescaled
   size at least p, so the entire error operator vanishes.

### Leading term and remainder

For each generator, the Witt lift gives a unit shift and a finite sum
of homogeneous corrections. Testing the dual weight on each singleton
forces every correction to stay on the original coordinate. Its larger
level weight forces all the terms to lie strictly higher. The proof
also checks that the leading terms and corrections commute.

For a translated point, a short shift costs at most two per selected
coordinate. Together with one unit of rounding and the previous margin
of three this gives the six in the new threshold. For a singleton the
same comparison applies to the polynomial with constant coefficient one
provided by the lift.

## Thresholds on a pair

[ThresholdExtension](ThresholdExtension.lean), P.M86419, leaves the
geometric point unchanged and supplies a threshold filtration for each
pair. Tag the first coordinate by false and the second by true. In the
flattened space write x and y for the two selectors at level j + 1,
where j is the index assigned to the pair. See [the choice of selectors](ThresholdExtension.lean#L232).

A selector picks one coordinate at a single level, with level zero
giving the zero vector. For i, k ≤ n, selectors of the same tagged coordinate
(β, tag) have covariance min(i, k) · κ. Selectors for distinct tagged
coordinates have zero covariance. The additional threshold uses the
sum of the first selector at j, the second at 1 and the first at j + 1.
Its variance is (4j + 2) · κ. The covariances with x and y are
(2j + 1) · κ and κ, respectively.

Both coordinates have variance (j + 1) · κ. The
[linear predictor](../RationalAbc/LocalEstimate/ThresholdRegression.lean)
and the residual variance are therefore

```text
m(x, y) = x + (j x + y) / (j + 1),
Var(residual) = 2κ · j / (j + 1) ≤ 2κ.
```

For κ > 0, if m(x, y) + s ≤ c throughout a measurable cell A and s ≥ 0, the
[Gaussian product law](../RationalAbc/LocalEstimate/GaussianRegression.lean)
bounds the probability of A together with the threshold event by

```text
exp(−s² / (4κ)) · Prob(A).
```

At j = 0 the residual vanishes. For s > 0 the event then has probability zero.
Pulling the event
back across the flattening map turns its probability into the length of
the intersection of A's cell subspace with the filtration at c. The
other two fields of the extension express splitting over measurable
cells and an inclusion at the sum of two cutoffs.

The [assembly checker](../scripts/check_local_assembly.py) matches
the declaration text after reversing the names and ignoring whitespace.
It compares only the statement for the adapted threshold tail proof.
Lean separately compares the threshold weights, the predictor and the
two predictor lemmas. The tail bound assumes the stated joint Gaussian
law and the covariance identities.
The construction of the joint law in the lattice still uses project 11.

## The final comparison

[CombineLocalBounds](CombineLocalBounds.lean) follows P.M77216. It
takes the two relative length estimates from P.M57609, lines 82–90,
and proves the comparison required in P.M67108, lines 54–61. There
are two changes of scale. With b Witt coordinates and e = 1/E, first
set A = na, ε = e/(2b) and N = ε/A. At the chosen σ the corresponding
box has parameters Aσ, Nσ and Δ = εNσ. Its scale conditions follow
from the explicit height bound, k ≥ 1 and σ ≥ (k + 1)F².

To use the same box for both estimates, take a precision D large
enough for the original approximation and the grid lift. Evaluate
words on representatives modulo pⁿ. Each slot has depth at most n,
so the representatives have the same truncated Witt vectors, hence
the same polynomial evaluations. The map on constraints changes
the cutoffs but preserves the number of leaves.

* **Upper bound.** Transfer the vanishing hypothesis to the
  representatives. For 0 < e ≤ 1/4 the inequality
  1 + e ≤ (1 + 3e)(1 − e) puts every test polynomial in the
  required weight space. The two threshold cutoffs add to the
  prescribed cutoff after the loss of e. The relative length is
  at most 5b/σ.
* **Lower bound.** The input a′ ≥ 3e gives (1 − e)a′ − e ≥ e because
  e(1 − 3e) ≥ 0. This permits the lower estimate at the reduced cutoff.
  Divide locally by Q, whose evaluation is nonzero.
  Congruence transfer puts QH in the word constraint. The remainder
  lies in the vanishing summand, so their sum meets the polynomial
  condition. For a word with m leaves the relative length is at
  least the mass bound minus (m + 1)5b/σ.

The [normalization lemmas](../RationalAbc/LocalEstimate/Normalization.lean)
use 5b ≤ F, k ≥ 1, m ≤ k and σ ≥ (k + 1)F². Multiplying the upper error by
F gives at most 1/k. The scaled loss on the lower side is at most
one. The height assumption supplies `hmass`, which says the scaled mass is
at least two. Subtracting the loss leaves at least one.

The [assembly checker](../scripts/check_local_assembly.py) compares
the seven helpers in the spaces and words sections in Lean. The
[source map](../data/local-assembly.tsv) also covers evaluation at
the prime and the final theorem. The comparison of source text for
the latter stops at its statement because the numerical arguments
were factored out. The evaluation at the geometric point and the
final application still need the full integration build.

## Assembling the local estimate

The first 23 definitions in [LocalEstimateInputs](LocalEstimateInputs.lean)
state the individual results. The next eleven record implications between
them and the desired estimate. For instance, `BoxMeasureBounds` is a
claim about Gaussian mass. The proof supplied to the constructor has
type `BoxReduction`, so it first needs the scale inequalities.

The [application](LocalEstimate.lean) supplies 24 arguments in the order
of P.M02305, lines 28–31. To follow the proof, start with the final
argument `combineLocalBounds` and trace its inputs backwards.

| Arguments | Role in P.M57609 |
| --- | --- |
| 1–5 | Extend the filtration, use the uniform scale and the trace to construct approximate lifts, and realize the cell action. |
| 6–8 | Shift weights, construct coefficient projections and control lengths under the lift. |
| 9–11 | Choose the scale and bound the mass of slabs and boxes. |
| 12–14 | Prove the lifted weight, threshold and word bounds once for both sides. |
| 15–18 | Bound the coordinate and box kernels, prove low-weight vanishing and use the translated span. |
| 19–20 | Deduce the upper and lower relative length bounds. |
| 21–24 | Use local division, congruence transfer and the explicit height to finish the comparison. |

The [source map](../data/local-assembly.tsv) records all 35 declarations
of P.M57609, including the constructor. The assembly checker restores
the names in the proof and checks the argument order in P.M02305.
In Lean it quantifies over the first 23 propositions and the target,
retains the eleven implications as local notation, and compares the
two constructor types. This checks the logic independently of the
particular geometric realization.

The weighted-count and local lift replays compare the types and bodies
of 32 distinct concrete predicates in Lean. Some occur in both replays.
`ThresholdExtensionInput` requires the original coordinate data and
`FinalComparisonInput` refers to this extension and the full local
statement. Their text is compared against the source. Elaborating these
two definitions and the complete application still requires project 11.

## One witness for all representatives

In P.M67108, lines 54–61, the space W, realization ζ, coordinate
family X and the scale σ precede the representatives y. The same
data must work for every y. [GeometricWitness](GeometricLengths.lean)
groups W, ζ and X with the realization and independence hypotheses.
The [length model](../RationalAbc/RuleRescaling.lean) keeps σ in the
index of the witness. Its length function takes y later.

The two versions of the word type have different constructors.
[LocalWords](LocalWords.lean) converts each point test and each
weight cutoff, preserving joins and meets. The maps are inverse.
The truncated polynomial interpretation reverses the order of
constraints, so the induction uses intersections for joins and sums
for meets.

[LengthBounds](LengthBounds.lean) checks the two tests where the
conversion matters. A finite join of point tests stays a finite
join for the upper bound. For the lower bound, every atom is still
bounded, the word has the same number of leaves, and membership
in the truncated subspace transfers. Changing the cutoffs commutes
with conversion. Thus the factor F and tolerance 1/E are the same
on both sides.

The Lean replay checks this argument for an arbitrary family of
lengths on the original words satisfying the estimate. The concrete
specialization in [GeometricLengths](GeometricLengths.lean) takes the
estimate from [P.M02305](LocalEstimate.lean). It uses the recursive
extension in P.M81580 and the [factorial extension](Elimination.lean)
to obtain uniform selection. For the explicit growth function, this
leaves a single input to the conditional abc and log gap statement,
the raw rule estimate for these same lengths. The concrete application
needs the original geometric imports and is outside the replay.

### Carrying the rules across

The direction changes twice in [RawRules](RawRules.lean). We start
with a rule system in the reading edition. To invoke the original
estimate, write each factor as its slot, its coefficient and its
converted word. Keep the order of each list, even when two factors
have the same slot. The join forming the target of a rule therefore
has the same number of leaves, and pairwise coprimality still refers
to the same pairs of integers.

The estimate gives an inequality for each converted rule. Read this
inequality back by identifying the target join and the two lengths
contributed by each factor. The coefficient sum, error term and
denominator are unchanged.

[UniformSelection](UniformSelection.lean) now supplies this raw
estimate from the lifts via P.M77876 and P.M35315. The scale comes
from the [standalone growth proof](../RationalAbc/Growth.lean).
The replay checks the two conversions together with both grid
extensions as hypotheses. The actual choice of geometric data and
the supply of lifts still belong to the optional integration.
