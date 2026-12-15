# Prime logarithms between x and 4x

Original mathematics by Alpöge, Anonymous and Claude, shared by project-zeros
and project-zilber-pink.

The two proofs use the same explicit estimate. For x ≥ 10⁶, the difference
θ(4x) − θ(x) is at least x (P.M52725, line 11, `w693425`).

* **Eventually.** Every sufficiently large real number exceeds that threshold.
  This gives P.M34157, line 20 (`w491866`), replacing the original asymptotic
  argument with the explicit estimate.
* **On a closed interval.** P.M34157, line 13 (`w035763`), identifies the
  difference with the sum of log p over primes in (x, 4x]. When x itself is
  prime, [x, 4x] includes one more term, log x ≥ 0. Otherwise the two sums
  coincide. The subset argument covers both cases and gives P.M52725,
  line 77 (`w997750`).

## Replay from the repository root

```sh
lake build +P.ZeroEstimates.C.ChebyshevThetaDyadicDifferenceBounds +P.ZeroEstimates.P.PrimeLogSumOnFourfoldIntervals
mkdir -p .lake/build/lib/lean/PrimeIntervals
lake env lean -o .lake/build/lib/lean/PrimeIntervals/Fourfold.olean PrimeIntervals/Fourfold.lean
lake env lean PrimeIntervals/Check.lean
```

The checker compares both types by definitional equality, checks axioms and
traces dependencies. It requires the explicit estimate for both proofs and
the interval identity for the closed sum. It rejects use of either original
conclusion, even through an intermediate lemma.
