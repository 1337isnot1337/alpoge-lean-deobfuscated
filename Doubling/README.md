# Why the doubling cost is quadratic in the logarithm

Original mathematics by Alpöge, Anonymous and Claude, project-zeros,
P.M70553 lines 11–74 (`w608477`). The [height comparison](../Edition/P/Zeta/H/HeightTransferEqualizerBounds.lean#L130)
needs one constant that works for every radius R ≥ 1, threshold Θ ≥ 0
and coefficient A ≥ 100.

Put X = 2R(1 + Θ), Y = 3R(1 + Θ) and L = log X.

1. **Choose the scale.** Bracket Y² between 2^k and 2^(k+1), with the
   upper inequality strict. Take n = k + 1. Even when Y² is itself a
   power of two, the extra step is affordable. We need coverage, not minimality.
2. **Count the steps.** Since Y ≤ 2X and X ≥ 2, log Y ≤ 2L. Thus
   n log 2 ≤ 2 log Y + log 2 ≤ 5L. Using log 2 ≥ 2/3 gives n ≤ 15L/2.
3. **Price one step.** The logarithm in the cost is
   (n + 1) log 2 + log Y ≤ 5L + L + 2L = 8L.
4. **Combine the bounds.** The variable cost is at most
   (15/2) · 3 · 8 · ARL² = 180 ARL². Since AR ≥ 100 and L ≥ 1/2,
   ARL² ≥ 25 absorbs the fixed cost 8.

The original proof chooses the least covering exponent and a constant of
200. The [teaching proof](Steps.lean) supplies 181 for the same existential
statement. No optimality claim is needed.

## Replay from the repository root

```sh
lake build +P.Zeta.D.DoublingStepCountLogSquareBound
mkdir -p .lake/build/lib/lean/Doubling
lake env lean -o .lake/build/lib/lean/Doubling/Steps.olean Doubling/Steps.lean
lake env lean Doubling/Check.lean
```

Only the checker imports the renamed module. It compares the full theorem
types by definitional equality and checks the axioms of both proofs against
the standard list of `propext`, `Classical.choice`, and `Quot.sound`.
