# A checked route to the finite description of the Skolem zeros

This ties together three teaching proofs already on main:

1. [TrailingZeroShift.lean](TrailingZeroShift.lean): with a zero final
   coefficient, the shorter recurrence represents the longer recurrence's
   tail, not necessarily its initial term.
2. [ComputePaddedRecurrenceTerms.lean](ComputePaddedRecurrenceTerms.lean):
   the recurrence terms can be evaluated by a primitive-recursive sliding
   window, including the archive's initialization convention.
3. [DescribePeriodicZeros.lean](DescribePeriodicZeros.lean): a finite scan
   gives the prefix and one period. The congruence representative lies
   strictly after the cutoff, and its progression does not run backward.

[ReadableZeroSetRoute.lean](ReadableZeroSetRoute.lean) connects these pieces
at the exact type of the original
[P.M85133 zero-set assembly](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L55-L60).
The result still assumes computable exponential-zero and
generator-discriminant bounds. The Edition supplies the periodicity
argument from those inputs and the computation of the period and cutoff.
The rewrite distinguishes those two tasks, then makes the call to the
standalone finite description explicit. It does not import the archived
final assembly in the teaching proof.

The compact example with coefficients [1, 0] and initial terms [0, 3]
has a zero in its prefix, although its shortened recurrence is always 3.
That is why the trailing-zero reduction and the separate prefix scan
must not be conflated.

The zero set can repeat even when the terms grow. Take `u_n = 2n` for
even `n` and `u_n = 0` for odd `n`. This satisfies
`u_(n+4) = 2*u_(n+2) - u_n`, has a zero at `0`, and is zero at exactly
the odd positive indices thereafter. The finite prefix is `{0}` and
the single tail progression starts at `1` with period `2`.

The companion checker compares the complete original type and standard
axioms, requires all three upstream teaching milestones, and rejects
delegation to the old zero-description assembly. This is one conditional
route, not a check of the full multi-part published statement.

## Replay from the repository root

With Lean and Mathlib pinned by the checkout and the Mathlib objects cached:

```sh
python3 scripts/check_examples.py SkolemZero --plan
lake env python3 scripts/check_examples.py SkolemZero
```

This also replays the three imported teaching steps and their exact checks.
It is not a build of the complete published Skolem entry.
