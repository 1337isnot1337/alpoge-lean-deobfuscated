# Quadratic sector rays

The horizontal rays `(t,h)` stay in a sector of positive slope once
`t > h/α`. If the quadratic part is a multiple of `(p*x + q*y)^2`,
with `p > 0` and `p + q*α < 0`, use the invertible change
`(x,y) = (-q*t + h,p*t)` instead. The linear form becomes `p*h`,
so its square contributes no degree in `t`. The two terms in
`α*x - y = -(p + q*α)*t + α*h` are positive for `t,h > 0`.
These lemmas give the ray families, not the later collision or lattice
count arguments, or the degree and slope classification.

The [archive source][archive] is `P.M60291`; the
[reversible source][reading] is
`P.Arithmetic.Q.QuadraticSectorPackingClassification`.

| Archive lines | Private declaration | Adapted theorem in `QuadraticSectorRays.lean` |
|---|---|---|
| [10–20][degree] | `w369867` | `firstDegreeLeOneWithSecondSquare` |
| [22–36][horizontal] | `w878715` | `linearRaysOfSmallFirstDegree` |
| [38–73][shear] | `w867440` | `linearRaysOfNegativeUpperEdge` |

The new private helper `invertibleRayCoordinates` extracts the coordinate
maps from archive lines 41–55. The only Edition import in the proof file
is `P.Arithmetic.S.SectorPackingReductionFramework` (P.M50596): it defines
`slopeSector` and imports `P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice`
(P.M88718), which defines the binary polynomials and the ray-family predicate.

## Pinned replay

Place both Lean files under `PolynomialValues/` in a checkout with the
repository's Lean 4.34.1 toolchain and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. From the checkout root:

```sh
# The original import chain ends in the umbrella Mathlib module.
# Skip this cache command if it is already populated.
lake exe cache get Mathlib
lake build '+P.Arithmetic.Q.QuadraticSectorPackingClassification:olean'
lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/PolynomialValues"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/PolynomialValues/QuadraticSectorRays.olean" \
  PolynomialValues/QuadraticSectorRays.lean
lean -DwarningAsError=true PolynomialValues/CheckQuadraticSectorRays.lean
SH
```

This builds the three-module Edition chain and checks only this teaching
file. No library-wide build or new Lake target is required. The checker
compares the three private reversible statements to the teaching statements
up to binder names, checks their implicit binder modes and standard axiom
sets, and rejects any transitive dependency on a declaration from P.M60291
in a teaching proof. It does not check the remaining results of P.M60291.

[archive]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M60291.lean
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/3c3c4a1a0630a7980fc5f6cdae47210eaee47286/Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean#L15-L78
[degree]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M60291.lean#L10-L20
[horizontal]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M60291.lean#L22-L36
[shear]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M60291.lean#L38-L73

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49502046525) passed the type, axiom and proof dependency checks.
