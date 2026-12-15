# Why does a height bound give finitely many points on a plane curve?

Let $G$ be a polynomial in two variables over a number field $K$. We assume
the geometric hypothesis `HasLargeHeight` after an embedding into the
algebraic numbers. The [definition](../../Edition/Statements/MordellPlaneCurves.lean)
includes irreducibility and a function field of genus at least two.

The [proof](Proof.lean) removes two extra parameters from the published
height estimate.

* Take the degree parameter from $G$. Bound its coefficient heights by summing
  their absolute values on the finite support and including the height of
  zero. This covers every exponent, even those outside the support.
* The estimate bounds the larger of two absolute logarithmic heights.
  Multiply by $[K:\mathbb Q]$ to recover the height used by Mathlib’s
  Northcott theorem for each coordinate.
* Northcott now gives two finite sets. Every affine solution
  $(x,y)\in K^2$ of $G(x,y)=0$ lies in their product.

The set in the conclusion consists of affine pairs over this fixed field.
The argument proves finiteness without enumerating the pairs.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/MordellPlaneCurvesProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/CurveNorthcott
```

See the [proof guide](../../Guides/MordellPlaneCurves.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
