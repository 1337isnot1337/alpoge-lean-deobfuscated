# Using the original lemmas

[The standalone draft](../RationalAbc.lean) exposes three hypotheses. This optional integration draft tries to supply them from project 11. It has not been compiled. The default Lake target only builds the standalone draft.

Start with [Witt coordinates](WittCoordinates.lean) for the polynomial variables, [vanishing](Vanishing.lean) for the submodule filtration and [the predicates](Predicates.lean) for the two-stage argument. These companion files give the definitions separately. The proofs below still refer to the corresponding upstream definitions.

1. [Construction](Construction.lean) takes [an auxiliary polynomial](AuxiliaryPolynomial.lean) and [an elimination result](Elimination.lean) and produces the certificate. It translates P.M58921. The [standalone support proof](../RationalAbc/Weights.lean) supplies the first eight inputs to P.M29792. The four remaining inputs cover divisibility, loss under differentiation, vanishing and elimination. [Follow the two inputs and the weight bounds in detail](CertificateFromBalance.md).
2. [Contradiction](Contradiction.lean) explains why vanishing modulo a prime that avoids the product bc rules out a counterexample. It translates P.M03901. [Follow the terminal contradiction in detail](PrimeAvoidingBC.md).
3. [PointWeights](PointWeights.lean) normalizes the heights of the factors found by [Factorization](../RationalAbc/Factorization.lean). [PolynomialBounds](PolynomialBounds.lean) controls the degrees and coefficients.
4. [FirstStage](FirstStage.lean) and [SecondStage](SecondStage.lean) put a polynomial in a submodule where its value must vanish. For each factor, [substitute its coordinates](CoordinateSubstitution.lean) and [expand in Taylor terms](FactorMembership.lean). The argument tracks [substitutions](SubstitutionWeights.lean) and [changes of variables](WeightTransfer.lean).
5. [UniformSelection](UniformSelection.lean) combines [the local estimate](LocalEstimate.lean) with [the lifting argument](Lifts.lean).
6. [RationalAbc](RationalAbc.lean) restores the original vanishing predicate, uses the upstream prime-selection estimate, and applies the readable cutoff proof. The last theorem targets the public statement and requests an axiom report.

The integration still imports 2,476 project 11 modules transitively. The original final proof P.M51623 and its proof wrapper are absent from this dependency graph. Importing the untranslated lemmas lets us test the surrounding argument while we continue to explain them.

## Checking the integration

Build the original project 11 with the pinned dependencies in a separate environment. Keep its source unchanged. Set `PROJECT11_LEAN_PATH` to the absolute search path from that build, including the original project libraries. From the root of this repository, run

```sh
set -eu
lake build RationalAbc
out=$(mktemp -d)
mkdir -p "$out/Integration"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:${PROJECT11_LEAN_PATH:?set the original project search path}"
for unit in AuxiliaryPolynomial Elimination WittCoordinates Vanishing Predicates CoordinateSubstitution FactorMembership \
            Construction Contradiction FirstStage SecondStage PointWeights PolynomialBounds \
            LocalEstimate Lifts UniformSelection WeightTransfer SubstitutionWeights RationalAbc; do
  lean -o "$out/Integration/$unit.olean" "Integration/$unit.lean"
done
```

Check the public theorem type and the axiom list. Record the two source revisions and any diagnostics. Even a successful integration still uses untranslated upstream mathematics.
