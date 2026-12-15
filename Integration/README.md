# Using the original lemmas

[The standalone draft](../RationalAbc.lean) assumes elimination, second-stage membership and uniform prime selection. The certificate and vanishing test are concrete. This optional integration draft connects the argument to project 11. The default Lake target builds only the standalone draft. The full integration has not been compiled.

Start with [Witt coordinates](WittCoordinates.lean) for the polynomial variables, [vanishing](Vanishing.lean) for the submodule filtration and [the predicates](Predicates.lean) for the two-stage argument. These companion files give the definitions separately. The proofs below still refer to the corresponding upstream definitions.

1. [AuxiliaryPolynomial](AuxiliaryPolynomial.lean) supplies all twelve inputs to the original assembly in P.M29792 from the [standalone proofs](../RationalAbc/Certificates.lean). The first projection gives the auxiliary polynomial. The second uses P.M55483 to obtain a separate family of certificates conditional on elimination. [Construction](Construction.lean) applies the [translation of P.M58921](../RationalAbc/Certificates/Construction.lean) at its original type. The rational abc argument uses the auxiliary polynomial and [elimination](Elimination.lean). [Follow the two inputs and the weight bounds in detail](CertificateFromBalance.md).
2. [Contradiction](Contradiction.lean) checks the recursion and the prime-selection predicate against P.M56484. The [standalone translation of P.M03901](../RationalAbc/WeightedPoint.lean) uses the lifted polynomial to contradict vanishing at a prime avoiding $bc$. [Follow the terminal contradiction in detail](PrimeAvoidingBC.md).
3. [PointWeights](PointWeights.lean) and [PolynomialBounds](PolynomialBounds.lean) check the [weighted point](../RationalAbc/WeightedPoint/PointWeights.lean) and [polynomial bounds](../RationalAbc/WeightedPoint/PolynomialBounds.lean) at the original types. Together with [Factorization](../RationalAbc/Factorization.lean) they supply the two arithmetic inputs to the contradiction.
4. [FirstStage](FirstStage.lean) and [SecondStage](SecondStage.lean) put a polynomial in a submodule where its value must vanish. For each factor, [substitute its coordinates](CoordinateSubstitution.lean) and [expand in Taylor terms](FactorMembership.lean). The argument tracks [substitutions](SubstitutionWeights.lean) and [changes of variables](WeightTransfer.lean).
5. [UniformSelection](UniformSelection.lean) combines [the local estimate](LocalEstimate.lean) with [the lifting argument](Lifts.lean).
6. [RationalAbc](RationalAbc.lean) restores the original vanishing predicate, uses the upstream prime-selection estimate, and applies the readable cutoff proof. The last theorem targets the public statement and requests an axiom report.

The integration still imports 2,471 project 11 modules transitively. The original final proof P.M51623 and its proof wrapper are absent from this dependency graph. Importing the untranslated lemmas lets us test the surrounding argument while we continue to explain them.

## Checking the integration

With [archive parts 10 and 11](../CONTRIBUTING.md#report-what-you-checked), `python3 scripts/check_abc.py ARCHIVE_DIR --all-weights` checks the proofs in `AuxiliaryPolynomial.lean`, `Construction.lean`, `PolynomialBounds.lean`, `PointWeights.lean` and `Contradiction.lean` against the replayed declarations. It omits their imports. The full build below also checks those imports and the other integration files.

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
