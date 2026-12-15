# A primitive on a right half-plane

After the logarithmic derivative has been continued, [the Dedekind zeta criterion](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/79023642e716f401d1ec62599822ddbff86e7e81/Edition/P/ZeroEstimates/D/DedekindZetaZeroFreeHalfPlaneCriterion.lean#L20-L28)
uses this primitive before exponentiating (archived P.M15506, line 23). This
draft does not prove that continuation or the zero-free criterion.

## What the proof keeps separate

1. **The tangent disk.** Horizontal displacement is bounded by complex
   distance, so a real-centered disk of radius $R-\sigma$ stays in the
   half-plane to the right of $\sigma$.
2. **The choice of disk.** At a point $z$ with horizontal gap
   $a=\operatorname{Re}(z)-\sigma>0$ and height $y=\operatorname{Im}(z)$, add
   $y^2/a+1$ to the real coordinate to choose the center. The squared radius
   exceeds the squared distance to $z$ by $a^2+2a+y^2$.
3. **The fixed basepoint.** The function being differentiated is a wedge
   integral based at $\sigma+1$. The local disk theorem instead uses the disk
   center. Their vertical integrals agree and their horizontal integrals
   differ by a constant real-axis integral. Thus the derivative computation
   never differentiates a moving center.

## Source and comparison

Alpöge, Anonymous and Claude, project-zeros [P.M53963](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
archive part 12. The archived and [reversible Edition versions](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/79023642e716f401d1ec62599822ddbff86e7e81/Edition/P/ZeroEstimates/H/HolomorphicPrimitiveOnRightHalfPlane.lean)
and the teaching proof each directly import only `Mathlib.Analysis.Complex.HasPrimitives`.

| Archive lines | Original `w883580` name | Edition `ZeroEstimates` name | Teaching name |
|---|---|---|---|
| 11–17 | `w729254` | `ball_real_subset_halfPlane` | `realTangentDiskSubsetHalfPlane` |
| 19–32 | `w826880` | `mem_ball_real_of_lt_re` | `halfPlanePointInTangentDisk` |
| 34–62 | `w570925` | `exists_primitive_on_halfPlane` | `existsPrimitiveOnRightHalfPlane` |

There are no private top-level declarations in the source. The local
positivity labels `w221876` (line 26) and `w296263` (line 54) read
`hRSubSigmaPos` and `hSigmaLtR` in Edition and become `radiusPositive` and
`centerInside` here. The two private teaching helpers extract the local
real-segment integrability proof (lines 46–53) and the eventual equality
after changing basepoint (lines 46–62).

The published part-12 archive checksum and the extracted source checksum
were verified, respectively:
- `Arithmetic_part12of14.tar.gz`: `824760f2607481c851d00aa8c5c52718ac53d715400694bda23120e6219d9334`
- `Arithmetic/project-zeros/src/P/M53963.lean`: `fe6707798aebda7f5a73afd52c2ca7249b2db8986f5ada69cf9a13467eadfcd8`

The inventory records a byte-identical project-zilber-pink copy. These
receipts identify the original text; the checker does not need the tarball.

## Narrow pinned replay

From the repository root, set `PACKET` to the directory containing the
two Lean files. Use the pinned toolchain and Mathlib revision. If the
Mathlib objects are not already cached, run
`lake exe cache get Mathlib.Analysis.Complex.HasPrimitives` first.

```sh
lake build +P.ZeroEstimates.H.HolomorphicPrimitiveOnRightHalfPlane
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$PACKET/RightHalfPlanePrimitive.lean" "$PACKET/CheckRightHalfPlanePrimitive.lean" "$work/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o RightHalfPlanePrimitive.olean RightHalfPlanePrimitive.lean
  lean "${flags[@]}" CheckRightHalfPlanePrimitive.lean
' bash "$work"
```

This builds one Edition module and checks the standalone translation; no
downstream module is built. The checker compares all three full types by
definitional equality (`rfl`), requires exactly `propext`, `Classical.choice`, and `Quot.sound`
on both sides, and checks that no reachable teaching declaration, including
the two private helpers, refers to a declaration of the Edition source module.
The contributor also tested Lean 4.35.0 with Mathlib `56a0058`.
The pinned toolchain uses Lean 4.34.1 with Mathlib `d13f23b7`.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49504435913) passed the exact type comparisons, standard-axiom audit, and proof-dependency checks.
