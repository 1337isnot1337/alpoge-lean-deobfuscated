# How the coefficient projections are built

The [vanishing argument](../RationalAbc/LocalEstimate/Projection.md) uses
a family of operators indexed by exponents. Where do they come from?
Fix the grid Z and a natural number h. Construct one polynomial F with
operator coefficients, then take π(a) to be its coefficient at a. Finite
support is automatic. The work is to prove the three laws required in
P.M31216, lines 85–91.

## How to multiply bounds

In [GridBlocks](GridBlocks.lean), P.M10111, lines 108–207, the relation
`WeightBound` concerns a nonzero block from t to u of the coefficient
at a. Its inequality is

```text
input cost(t) + required gain ≤ weight(a) + output cost(u).
```

When two factors multiply, a coefficient splits into pairs of exponents.
Insert the sum of the grid projections between the operators. A nonzero
summand has an intermediate grid point. The output cost of the first
factor cancels the input cost of the next one. This is why the relation
allows two different costs. The cost used in the construction is the
weight of the coordinates still to be processed.

## One factor per coordinate

In [ProjectionFactors](ProjectionFactors.lean), P.M34782, lines 14–39,
let T = pʲh for a coordinate β at level j. Write X for its formal variable,
ν for the step, R for the correction and Pᵥ for the projection onto the
slice with β-coordinate v. The factor at β is

```text
Σ (X − R)ᵛ ν^(T − v) Pᵥ       for 0 ≤ v ≤ T.
```

For example, at T = 1 the factor is νP₀ + (X − R)P₁. The slice on the
right selects which summand acts. Removing R gives the leading factor.
The ordered product applies the factors from low to high levels. Each
correction only changes levels still to come. This permits the weight
bound to pass through the product without commuting arbitrary operators.

## Reading off the three laws

[CoefficientProjections](CoefficientProjections.lean) finishes P.M76710.

1. **Degree**, lines 15–83. Give each slot its own weight, then negate
   the weights. The two inequalities force equality between the slot
   weight of a and the corresponding weight of the input grid point.
2. **Linearity**, lines 85–170. Moving a generator through its factor
   yields multiplication by X and a boundary term at power T + 1.
   That term has slot weight greater than h. For weight at most h,
   extracting the coefficient therefore lowers the exponent at β by
   one, giving zero when that exponent was already zero.
3. **Length**, lines 172–333. A correction has ordinary degree at least
   two. The difference from the leading product increases total degree
   by at least one. Thus at or below the input degree only the diagonal
   term survives. Remove an input of minimal total degree. When the
   corresponding coefficient kills the subspace, its component there
   lies in the kernel of the full step product. Induction bounds the
   remaining length. Grading of the kernel lets us sum the bounds.

The [declaration map](../data/coefficient-projections.tsv) covers the
three source files. The final theorem supplies the original input
`w239211` from P.M57609, lines 31–32. It assumes a grid satisfying
the generator, shift and commutation laws.
