# Computing padded integer recurrence terms

This passage adapts
[project-03 P.M65092, lines 10–180](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M65092.lean#L10-L180).
It certifies computation of individual terms. It does not decide whether a
zero exists or give a bound for finding one.

The coefficient count fixes the window length. Missing initial values
are zero, excess entries are dropped, and the last coefficient multiplies
the oldest value. For example, coefficients [2, -1] and initial list [3]
start with the padded window [3, 0]. The next term is 2·0 - 3 = -3,
so the next window is [0, -3].

The implementation shifts a list instead of updating a function on a
finite index type. `List.ofFn` commutes with one update and therefore with
all iterates. At order zero the list is empty initially and becomes [0]
after one update, so the defaulted read gives zero in both cases.
Signed arithmetic uses pairs of natural numbers representing their
difference. With this encoding the dot product, shifting and iteration
are primitive recursive.

## Source map

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w904154`, 10–12 | `encode_intEquivNatSumNat` | `integerSignEncodingAgrees` |
| `w872373`, 14–15 | `primrec_intEquivNatSumNat` | `integerSignEncodingPrimrec` |
| `w337635`, 17–20 | `primrec_intEquivNatSumNat_symm` | `integerSignDecodingPrimrec` |
| `w735347`, 22 | `intSplitPosNeg` | `integerParts` |
| `w278893`, 24 | `natPairSubInt` | `integerOfParts` |
| `w847268`, 26–32 | `primrec_intSplitPosNeg` | `integerPartsPrimrec` |
| `w236979`, 34–52 | `primrec_natPairSubInt` | `integerOfPartsPrimrec` |
| `w220438`, 54–65 | `primrec2_int_add` | `integerAdditionPrimrec` |
| `w117494`, 67–80 | `primrec2_int_mul` | `integerMultiplicationPrimrec` |
| `w992667`, 82–85 | `primrec_list_int_sum` | `integerListSumPrimrec` |
| `w701886`, 87–88 | `listRecNextTerm` | `nextWindowValue` |
| `w387415`, 90 | `listRecStep` | `slideListWindow` |
| `w264951`, 92–93 | `listRecInit` | `initialListWindow` |
| `w716598`, 95–96 | `listRecEval` | `evaluateListWindow` |
| `w314535`, 98–106 | `listRecNextTerm_ofFn` | `nextWindowValueFromFinState` |
| `w048348`, 108–119 | `ofFn_recStep_eq_listRecStep` | `oneUpdateCommutesWithListWindow` |
| `w423284`, 121–128 | `listRecStep_iterate_ofFn` | `iteratedWindowMatchesFinState` |
| `w679693`, 130–137 | `listRecStep_nil_iterate` | `emptyCoefficientWindow` |
| `w060557`, 139–152 | `listRecEval_eq_recSeqList` | `listWindowEvaluatesSpecifiedTerm` |
| `w038843`, 154–162 | `primrec2_listRecNextTerm` | `nextWindowValuePrimrec` |
| `w988395`, 164–165 | `primrec2_listRecStep` | `slideListWindowPrimrec` |
| `w765966`, 167–169 | `primrec2_listRecInit` | `initialListWindowPrimrec` |
| `w121718`, 171–177 | `primrec_listRecEval` | `evaluateListWindowPrimrec` |
| `w623125`, 179–180 | `computable_recSeqList` | `computePaddedRecurrenceTerms` |

The [shared specification](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M75280.lean#L133-L134)
is unchanged. The enclosing [reduction at P.M85133, lines 52 and 60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L46-L60)
uses this evaluator both for bounded zero search and for the prefix-and-tail
description of all zeros. Those applications and their arithmetic bounds
are not imported here.

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
(
  set -e
  lake build +P.Roth.R.RecurrenceSequenceComputability
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/ComputePaddedRecurrenceTerms.olean" SkolemZero/ComputePaddedRecurrenceTerms.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckComputePaddedRecurrenceTerms.lean
  ' sh "$tmp"
)
```

This reaches the original comparison module and its eleven-module Edition
definition closure, plus Mathlib, not the Skolem entry point. The checker
compares the value of the shared statement, the complete types of all 24
declarations, and the values of the six definitions. It rejects nonstandard
axioms and any transitive dependency on a declaration from the
[original proof module](../Edition/P/Roth/R/RecurrenceSequenceComputability.lean).

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507783775) checked all 24 full types, six definition values, standard axioms only, and the proof dependency audit.
