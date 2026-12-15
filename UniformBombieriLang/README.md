# A generic tuple for an irreducible family

A “generic tuple” here has exactly the polynomial relations shared by
all points of a nonempty family `Z`. The interesting part is “exactly”:
specializing to an individual point can introduce extra relations. For
example, in the affine line over an infinite field `k`, the generic
coordinate `t` can live in `k(t)`. Every particular `c : k` satisfies
`X - c = 0`, but no such equation holds throughout the line.

The proof separates three steps. Nonemptiness excludes `1` from the
vanishing ideal. The irreducibility test makes the ideal prime: if a
product vanishes on the whole family, one factor must vanish on the
whole family. Finally, the residue-field map at that prime has exactly
that kernel. The generic coordinates are the images of the variables.

[Project-04 P.M95177, lines 8–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95177.lean#L8-L30)
is the source declaration `gen`.
[Lines 11–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95177.lean#L11-L21)
make the ideal prime; lines 22–30 identify evaluation with the residue
map. The caller at
[P.M95177:46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M95177.lean#L44-L60)
uses the exact relations to show that a covering piece collapses to a
single point when all generic coordinates come from the base field.

[CheckGenericTuple.lean](CheckGenericTuple.lean) checks the full type
against
[`gen` in Edition](../Edition/P/AdditionalResults/G/GenericPointsAndCosetCovers.lean#L14-L36),
checks the standard axioms, and rejects delegation to the original
proof module. No Uniform Bombieri–Lang conclusion is proved here.

## Narrow replay

With the repository's pinned Lean 4.34.1 and Mathlib cache available,
run from the repository root:

```sh
lake build +P.AdditionalResults.G.GenericPointsAndCosetCovers
tmp="$(mktemp -d)"
mkdir -p "$tmp/UniformBombieriLang"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/UniformBombieriLang/GenericTuple.olean" UniformBombieriLang/GenericTuple.lean
  run_lean UniformBombieriLang/CheckGenericTuple.lean
' sh "$tmp"
```

The teaching file has only Mathlib imports. The Edition build is only
for the comparison; it is not a build of the published theorem.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49504812484) passed the exact type, standard-axiom and proof-dependency checks.

## Related passages

- [Linear pullback of a system of equations](LinearPullback.md): track the degree and recover the original cut-out set after applying the linear map.
- [Conditional projection and dominance](ProjectionDominance.md): use the common kernel to compare the ratio fields before invoking the stated transfer hypothesis.
- [A separator from a bounded cover](CoveredSetSeparator.md): multiply one equation per proper piece and use the given witness to prove the product does not vanish everywhere.
