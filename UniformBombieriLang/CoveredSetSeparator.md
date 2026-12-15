# One polynomial for a bounded cover

Suppose a set `P` is covered by at most `c` pieces of an ambient set
`X`, each cut out by equations of degree at most `d`. The hypotheses
say `X` has a dominance witness and none of the pieces does, so each
piece is proper. At a point of `X` outside a piece, at least one of
that piece's defining equations is nonzero. Choose one such equation
per piece and take their product. It vanishes on `P` and has total
degree at most `c*d`.

Why doesn't the product vanish everywhere on `X`? Properness alone
does not suffice. On the union of the two axes `xy=0`, neither `x`
nor `y` is identically zero, but their product is. Here the given
dominance witness supplies one evaluation into a field whose kernel
consists exactly of the polynomials vanishing on `X`. Every chosen
factor is nonzero under that same evaluation, hence so is their
product. This is the step that forces the product to be nonzero at
some point of `X`.

[Project-04 P.M93769, lines 72–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L72-L84)
is the exact separator theorem. It uses the dominance witness rather
than constructing one. It does not construct the cover or prove the
subsequent counting bound.

[CheckCoveredSetSeparator.lean](CheckCoveredSetSeparator.lean) checks
the full type against the [Edition declaration](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L78-L90),
checks its axioms, and rejects delegation to the original proof module.

## Narrow replay

With the repository's pinned Lean 4.34.1 Mathlib cache available,
run from the repository root:

```sh
lake build +P.UniformPoints.C.CutOutSetsDescentAndProjection
tmp="$(mktemp -d)"
mkdir -p "$tmp/UniformBombieriLang"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/UniformBombieriLang/CoveredSetSeparator.olean" UniformBombieriLang/CoveredSetSeparator.lean
  run_lean UniformBombieriLang/CheckCoveredSetSeparator.lean
' sh "$tmp"
```

The separator proof imports the existing interface definitions. It does not
depend on the generic tuple or projection teaching files.
