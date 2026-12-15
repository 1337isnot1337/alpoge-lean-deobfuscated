# Why the field survives a linear projection

The [generic tuple](README.md) records all equations of a family, and
[linear pullback](LinearPullback.md) lets us compare those equations with
the equations defining the image closure. But equal equations do not
mean equal values in the two ambient fields.

What is equal is the kernel of the two evaluations. The kernel is
prime, and both evaluations factor through the fraction field of the
quotient by that prime. Adjoin the numerator-to-denominator ratios
there. Its images in the two ambient fields are the two ratio fields,
so they are isomorphic over the base field. This accounts both for
the exact image of the field embedding and for the fact that the second
ratio field cannot collapse to the base if the first did not.

For example, the evaluations `X ↦ √2` and `X ↦ -√2` over `ℚ`
have the same kernel `(X²-2)`. The images of `1/X` need not be
equal; conjugation identifies the fields they generate.

[Project-04 P.M93769, lines 29–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L29-L60)
is the conditional projection theorem. Its last twenty lines combine
the equal kernels, common residue field, and transport of the ratio
field. [RatioFieldTransport.lean](RatioFieldTransport.lean) isolates
that field argument. [ProjectionDominance.lean](ProjectionDominance.lean)
also proves the image closure irreducible, and uses the field transport
to pull a dominance witness back without raising its polynomial degrees.
It still assumes that general type transfers along the indicated field
embeddings. It does not prove that transfer or the counting theorem.

[CheckProjectionDominance.lean](CheckProjectionDominance.lean) compares
the complete conditional type to the
[Edition theorem](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L35-L66),
checks the axioms, and requires the new proofs rather than the old
projection or generic-point proof modules.

## Narrow replay

With the generic tuple and linear pullback companions present and the
repository's pinned Lean 4.34.1 Mathlib cache available, run from the root:

```sh
lake build +P.UniformPoints.C.CutOutSetsDescentAndProjection
tmp="$(mktemp -d)"
mkdir -p "$tmp/UniformBombieriLang"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  for stem in GenericTuple LinearPullback RatioFieldTransport ProjectionDominance; do
    run_lean -o "$1/UniformBombieriLang/$stem.olean" "UniformBombieriLang/$stem.lean"
  done
  run_lean UniformBombieriLang/CheckProjectionDominance.lean
' sh "$tmp"
```

The field argument only imports Mathlib. The projection wrapper imports
the earlier interface declarations, not the original projection proof.
