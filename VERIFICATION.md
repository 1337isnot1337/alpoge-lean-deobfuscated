# Checked teaching translations

A check applies to one complete project 11 module in the teaching collection.
It does not discharge hypotheses of the translated theorems or certify a
published conjecture. The [reversible edition](Edition/STATUS.md) has its
own coverage measure.

## Mordell arithmetic

The three Lean files below reorganize eight source modules. To locate any
private helper as well as each public result, follow the
[159 declaration mappings](data/mordell-arithmetic.tsv).

| Source | What to look for in the proof |
| --- | --- |
| P.M06486 | [Homogenization](MordellPlaneCurves/Arith/PolynomialHeights.lean#L47). At fixed total degree, one exponent determines the other. Setting the first variable to one therefore preserves the coefficients, which lets us recover a homogeneous factor from its one-variable version. |
| P.M10991 | [Witt carry terms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L285). Derive the second-coordinate identities over the integers, where we can cancel the prime. Only then reduce modulo the prime, where its multiple in the product formula vanishes. |
| P.M20366 | [Differentiating the coefficients](MordellPlaneCurves/Arith/PolynomialHeights.lean#L372). One variable belongs to the coefficient ring. Differentiating there gives a derivation. Combining it with the outer derivative gives a derivation that kills the original polynomial. |
| P.M29764 | [Weighted differentiation](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L72). A surviving monomial loses one copy of the differentiated variable. Its degree drops by that variable’s weight. Integer weights let this subtraction be literal. |
| P.M36846 | [Homogeneous ideal membership](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L110). Project a representation onto the desired degree. For a homogeneous generator of degree d, keep only the component of its coefficient in degree e − d. When d exceeds e the contribution vanishes. |
| P.M51868 | [Sylvester rank](MordellPlaneCurves/Arith/PolynomialHeights.lean#L757). Dividing both polynomials by their gcd makes the quotients coprime. A degree bound then forces the auxiliary kernel element to vanish. The rank lower bound uses the exact degree of the nonzero polynomial δ. |
| P.M94190 | [Height and norm bounds](MordellPlaneCurves/Arith/NumberFieldHeights.lean#L37). Bound the determinant at each complex embedding by expanding over permutations, then take the maximum. For divisibility, the norm of the principal ideal gives the absolute norm of its generator. The last step handles its sign. |
| P.M98036 | [Splitting binary forms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L217). The value of Δ at (0,1) is nonzero. This lets the proof trade a high power of the second variable for a multiple of a power of Δ plus a term with higher first-variable exponent. The degree hypothesis keeps the trade possible until the target exponent is reached. |

## Reproduce the checks

Use the pinned Lean toolchain and Mathlib dependency. With parts 10 and 11
of the [Arithmetic archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
in one directory, run

```sh
python3 scripts/verification.py mordell-arithmetic ARCHIVE_DIR
```

The command builds the translated Lean modules and replays the source
declarations from the archives in Lean. It compares every mapped type and
checks definitional equality of each definition and abbreviation. It also
collects the transitive axioms of every mapped translation. The only allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The reading notes above record the separate mathematical review, assisted by
AI. They explain the main step and call out hypotheses that affect its use.
This review does not constitute independent peer review of the original work.
