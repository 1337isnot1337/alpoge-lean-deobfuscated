# Describing the whole zero set from a periodic tail

This is [project-03 P.M96593, lines 8–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M96593.lean#L8-L139), not a new periodicity or nonnegativity theorem. It takes as inputs computable recurrence evaluation, a computable period and cutoff, and a proof that zero detection is periodic strictly after that cutoff. It returns a computable description of *all* the zeros.

For a concrete input, let B denote its cutoff and L its positive period. The description retains every zero up through B. In the next L terms, a zero at s represents the progression s, s + L, s + 2L, and so on. The offset (k - (B + 1)) % L sends a late index k to the first tail window, not back to an arbitrary residue in [0, L). For example, with B = 4 and L = 3, index 14 has representative 5, not 2. A zero at 2 must be checked separately in the prefix.

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w049015`, 8–13 | `nat_abs_le_encode` | `integerMagnitudeLeCode` |
| `w018349`, 15–16 | `maxIntegerEncoding` | `maximumIntegerCode` |
| `w664448`, 18–26 | `nat_abs_le_max_encoding` | `entryMagnitudeLeMaximumCode` |
| `w635167`, 28–31 | `max_integer_encoding_primrec` | `maximumIntegerCodePrimrec` |
| `w192584`, 33–50 | `computable_range_filter_map` | `computableBoundedScan` |
| `w384521`, 52–58 | `finiteAndPeriodicZeroLists` | `describeZeros` |
| `w527633`, 60–84 | `recurrence_zero_description_computable` | `describeZerosComputable` |
| `w921269`, 86–135 | `recurrence_zero_iff_mem_description` | `recurrenceZeroIffDescribed` |
| `w933520`, 137–139 | `computable_zeros_of_periodicity` | `computableZeroSetFromTailPeriodicity` |

The [shared theorem specification](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M75280.lean#L139-L141) is unchanged. The two data constructors separate prefix indices and tail progressions.
`canonicalTailOffsetProperties` isolates the window and congruence facts; `zeroIffInSplitDescription` proves that these imply correctness for any integer sequence. Computability is independent of the periodicity premise: one finite scan records an index and the other records a start and period. The code maximum, initial padding rule and result predicates are unchanged.

At [P.M85133, line 60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L60) the enclosing reduction supplies this theorem together with a computable period, cutoff and recurrence evaluation. The teaching file does not import that reduction.

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
(
  set -e
  lake build +P.Roth.C.ComputablePeriodicRecurrenceZeros
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/DescribePeriodicZeros.olean" SkolemZero/DescribePeriodicZeros.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckDescribePeriodicZeros.lean
  ' sh "$tmp"
)
```

This builds the original comparison module and its eleven-module Edition
definition closure plus Mathlib, not the Skolem entry point. The checker
compares the shared statement value, the seven theorem types, and the two
definition types and values. It rejects nonstandard axioms and any
transitive dependency on a declaration from the
[original proof module](../Edition/P/Roth/C/ComputablePeriodicRecurrenceZeros.lean).

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49506411685) passed exact comparisons, standard axioms only, and the proof dependency audit.
