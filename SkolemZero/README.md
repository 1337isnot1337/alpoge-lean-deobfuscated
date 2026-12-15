# Dropping a zero last coefficient

This standalone passage adapts
[project-03 P.M49425, lines 8–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M49425.lean#L8-L48).
It is a state-shift argument for the zero-set recurrence convention, not a
positivity test or a new estimate on zeros.

In this convention, the last coefficient multiplies the oldest term in the
state. When it vanishes, dropping that coefficient and the oldest state
entry commutes with the recurrence update. The proof makes this identity
explicit and uses semiconjugacy to iterate it. At positive reduced order,
the first update sends the old second entry to the front, accounting for the
index shift. At reduced order zero, both the shorter sequence and the tail
of the order-one sequence vanish.

For example, coefficients [1, 0] and initial terms [0, 3] give
0, 3, 3, and so on. The shortened state starts at 3 and agrees with the
original tail. A search for the first zero must still inspect the prefix.

| Archive declaration and lines | Teaching declaration |
| --- | --- |
| `w609434`, 8–19 | `suffixEntryAfterStep` (private) |
| `w744349`, 21–32 | `suffixEntryAfterIterating` (private) |
| `w947917`, 34–48 | `shiftAfterDroppingZeroLastCoefficient` |

The [shared specification](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M75280.lean#L116-L118)
and recurrence operations are unchanged. The
[reversible reading](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean)
is the comparison reference, not a proof import of the teaching file.

## Replay

From the repository root, with the toolchain and Mathlib revision pinned by
the repository:

```sh
lake build +P.Roth.R.RecurrenceLastCoefficientZero
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/TrailingZeroShift.olean" SkolemZero/TrailingZeroShift.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckTrailingZeroShift.lean
  ' sh "$tmp"
)
```

The check compares the shared specification's value and the entire types
of the three declarations, including the private lemmas. It reports axiom
dependencies and rejects any nonstandard axiom or transitive use of the
three original proofs. The teaching file imports the shared specification
only. The replay does not change the default Lake target or the Edition
build records.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49501799128) passed the type, axiom and proof dependency checks.
