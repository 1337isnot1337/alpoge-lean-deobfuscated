# Using the original lemmas

[The standalone draft](../RationalAbc.lean) assumes elimination and uniform prime selection. It proves [both membership stages](../RationalAbc/Membership.lean) for the original certificate and vanishing test. This optional integration draft connects the argument to project 11. The default Lake target builds only the standalone draft. The full integration has not been compiled.

Start with [Witt coordinates](WittCoordinates.lean) for the polynomial variables, [vanishing](Vanishing.lean) for the submodule filtration and [the predicates](Predicates.lean) for the two-stage argument. These companion files give the definitions separately. The proofs below still refer to the corresponding upstream definitions.

1. [AuxiliaryPolynomial](AuxiliaryPolynomial.lean) supplies all twelve inputs to the original assembly in P.M29792 from the [standalone proofs](../RationalAbc/Certificates.lean). The first projection gives the auxiliary polynomial. The second uses P.M55483 to obtain a separate family of certificates conditional on elimination. [Construction](Construction.lean) applies the [translation of P.M58921](../RationalAbc/Certificates/Construction.lean) at its original type. The rational abc argument uses the auxiliary polynomial and [elimination](Elimination.lean). [Follow the two inputs and the weight bounds in detail](CertificateFromBalance.md).
2. [Contradiction](Contradiction.lean) checks the recursion and the prime-selection predicate against P.M56484. The [standalone translation of P.M03901](../RationalAbc/WeightedPoint.lean) uses the lifted polynomial to contradict vanishing at a prime avoiding $bc$. [Follow the terminal contradiction in detail](PrimeAvoidingBC.md).
3. [PointWeights](PointWeights.lean) and [PolynomialBounds](PolynomialBounds.lean) check the [weighted point](../RationalAbc/WeightedPoint/PointWeights.lean) and [polynomial bounds](../RationalAbc/WeightedPoint/PolynomialBounds.lean) at the original types. Together with [Factorization](../RationalAbc/Factorization.lean) they supply the two arithmetic inputs to the contradiction.
4. [FirstStage](FirstStage.lean) and [SecondStage](SecondStage.lean) check the two [standalone reductions](../RationalAbc/Membership.lean) at their original types. The first uses [coordinate substitution](CoordinateSubstitution.lean), [bounds for substitution](SubstitutionWeights.lean) and [Taylor expansion](FactorMembership.lean). The second uses [two decompositions](../RationalAbc/Membership/BinaryForms.lean) of the same binary form. Both use [weight transfer](WeightTransfer.lean).
5. [UniformSelection](UniformSelection.lean) combines [the local estimate](LocalEstimate.lean) with [the lifting argument](Lifts.lean). [LocalParameters](LocalParameters.lean) supplies the [height and scale inequalities](../RationalAbc/LocalEstimate.md) to the original assembly. [LocalGeometry](LocalGeometry.lean) supplies the [Gaussian slab and box estimates](../RationalAbc/LocalEstimate/Gaussian.md). [LocalArithmetic](LocalArithmetic.lean) supplies [local division and congruence transfer](../RationalAbc/LocalEstimate/Division.md). [TranslatedSpan](TranslatedSpan.lean) applies [finite-dimensional duality](../RationalAbc/LocalEstimate/TranslatedSpan.md) to common vanishing. [LowWeightProjection](LowWeightProjection.lean) supplies [the lift length and coefficient bounds](../RationalAbc/LocalEstimate/Projection.md). [GridShifts](GridShifts.lean) supplies the [monomial shift and unit laws](../RationalAbc/LocalEstimate/GridShifts.md). [CoefficientProjections](CoefficientProjections.md) constructs the coefficient family from the ordered product of the grid factors. [The two atomic estimates](LocalBounds.md) control weights and translated thresholds. [LiftWordBounds](LiftWordBounds.lean) propagates them through lattice expressions. [The kernel estimates](LocalBounds.md#the-box-outside-the-kernel) bound the length lost to the product of coordinate shifts. [CellTrace](CellTrace.lean) shows that splitting over measurable cells gives a graded trace. [ApproximateLifts](ApproximateLifts.lean) composes it with the finite grid lift. The [two relative length bounds](LocalBounds.md#bounds-on-relative-length) compare the translated span and the surviving box with the original cells.
6. [RationalAbc](RationalAbc.lean) restores the original vanishing predicate, uses the upstream prime-selection estimate, and applies the readable cutoff proof. The last theorem targets the public statement and requests an axiom report.

The [scale estimates](../RationalAbc/Lifts/ScaleParameters.md) explain the three parameters, the ceiling on the number of summands and the error budget in the size induction. The [equivariant choice argument](../RationalAbc/Lifts/EquivariantChoice.md) explains when a lift can depend on a single draw even if its formula uses two.

The [half-scale distance bound](../RationalAbc/Lifts/HalfScaleDistance.md) is proved for any Hadamard metric cone. [Its application to filtrations](Lifts.lean#L157-L162) uses the original metric instances. The standalone checker compares the two metric structures and replays the general inequality. The specialization still needs an integration build.

The integration still imports 2,334 project 11 modules transitively. The original final proof P.M51623 and its proof wrapper are absent from this dependency graph. Importing the untranslated lemmas lets us test the surrounding argument while we continue to explain them.

## Checking the integration

With [archive parts 10 and 11](../CONTRIBUTING.md#report-what-you-checked), `python3 scripts/check_abc.py ARCHIVE_DIR --all-weights` checks fifteen files against the replayed declarations. These are `AuxiliaryPolynomial`, `Construction`, `PolynomialBounds`, `PointWeights`, `Contradiction`, `LocalParameters`, `LocalGeometry`, `LocalArithmetic`, `TranslatedSpan` and the six membership files in step 4. It also checks the assembly of the membership argument from P.M51623, line 29. The replay omits the imports of the fifteen files. The full build below also checks those imports and the other integration files.

A separate check, `python3 scripts/check_local_lifts.py ARCHIVE_DIR`, replays P.M45432, P.M76083, P.M79791 and P.M83716. It includes the original lattice, action, valuation, projection and lift definitions. It compares four public inputs with the proofs in [GridShifts](GridShifts.lean), [LowWeightProjection](LowWeightProjection.lean) and [LiftWordBounds](LiftWordBounds.lean) after replaying [LocalArithmetic](LocalArithmetic.lean). It also compares the three private distance lemmas in P.M83716. The generalized helper statements in the reading edition are documented separately.

The same command checks all [110 declarations](../data/coefficient-projections.tsv) from P.M10111, P.M34782 and P.M76710, including the 17 definition and abbreviation values. It checks twelve assembly inputs for unexpected axioms. The original proof replay uses the additive group of the ring for subtraction. Five tactic lines in the first two source files use explicit distributivity, cancellation or `erw` because the standalone imports expose different typeclass paths to the same operations. The [replay script](../scripts/check_local_lifts.py) verifies each affected line before applying these changes in memory. All statements and definitions are preserved. When the elaborator stops at the two different recursion helpers for the ordered product, the checker asks the Lean kernel directly for definitional equality.

The script also checks [all 46 declarations](../data/local-bounds.tsv) in seven local modules, including the two definition values in the [cell trace](LocalBounds.md#tracing-cells-to-the-grid). It replays the relevant cell, length and image lemmas. The [guide](LocalBounds.md) explains the geometry of the bounds. P.M76110 and P.M79791 both use the private name `w843908` for an indicator formula. The one-file replay gives the helper in P.M79791 a distinct name at its declaration and its only use.

| Original | Reading edition |
| --- | --- |
| P.M83101 | [LiftWeightBounds](LiftWeightBounds.lean) |
| P.M16142 | [LiftThresholdBounds](LiftThresholdBounds.lean) |
| P.M28370 | [CoordinateKernel](CoordinateKernel.lean) |
| P.M43350 | [BoxKernel](BoxKernel.lean) |
| P.M76110 | [RelativeUpperBound](RelativeUpperBound.lean) |
| P.M68730 | [RelativeLowerBound](RelativeLowerBound.lean) |
| P.M55470 | [CellTrace](CellTrace.lean) |

A second Lean process checks [22 declarations](../data/grid-lifts.tsv), including the private lemmas, and audits the two public theorems. [UniformLiftScale](UniformLiftScale.lean), P.M75652, bounds the growth of a box of multi-indices and uses it to normalize length. [ApproximateLifts](ApproximateLifts.lean), P.M73290, uses the resulting scale after extracting the cell grid as in P.M17319 through line 341. The separate process keeps the two original private helpers called `w813108` in P.M55470 and P.M73290 distinct. The [guide](LocalBounds.md#from-floor-labels-to-an-approximate-lift) explains the error bounds.

The third replay checks the [cell representation](CellRepresentation.lean), P.M72799. It includes the Witt lifting theorem from P.M91836 and the required polynomial and p-adic inputs. Lean compares [28 declaration types](../data/cell-representation.tsv) and three definition bodies, then audits the public theorem. Use `--part cells` to run this comparison separately. The [guide](LocalBounds.md#coarsening-the-grid) traces the support restrictions on the action.

[ThresholdExtension](ThresholdExtension.lean), P.M86419, adds an extra threshold to each pair. Its [probability calculation](../RationalAbc/LocalEstimate/ThresholdRegression.lean) builds independently. Run `python3 scripts/check_local_assembly.py ARCHIVE_DIR` to compare the two definitions and two arithmetic lemmas in Lean. The [source map](../data/local-assembly.tsv) also covers [the final comparison](CombineLocalBounds.lean), P.M77216. Lean checks seven of its helpers and the [normalization inequalities](../RationalAbc/LocalEstimate/Normalization.lean). The [guide](LocalBounds.md#the-final-comparison) explains both estimates. The proof that realizes the joint law on the lattice still needs the original imports. See the [threshold guide](LocalBounds.md#thresholds-on-a-pair).

[LocalEstimateInputs](LocalEstimateInputs.lean) gives the 34 predicates and constructor of P.M57609. See [how the 24 arguments fit together](LocalBounds.md#assembling-the-local-estimate). The same assembly command checks the argument order in P.M02305 and replays the constructor with its base predicates as variables. The weighted-count and local lift replays compare 32 of the concrete predicates. The two remaining predicates depend on the original geometric data and the full local statement.

[LocalWords](LocalWords.lean) converts between the two versions of a constraint word. [LengthBounds](LengthBounds.lean) transports the five length inequalities and the rescaling to the [standalone length model](../RationalAbc/RuleRescaling.lean). [RawRules](RawRules.lean) writes the rules in the original language and carries their inequalities back. The local assembly command replays both conversions and checks their use together at the explicit growth function. [GeometricLengths](GeometricLengths.lean) specializes them to the actual geometric family and applies the [uniform selection theorem](../RationalAbc/LocalAssembly.lean). This specialization requires the full build. See [the witness and its quantifiers](LocalBounds.md#one-witness-for-all-representatives).

Build the original project 11 with the pinned dependencies in a separate environment. Keep its source unchanged. Set `PROJECT11_LEAN_PATH` to the absolute search path from that build, including the original project libraries. From the root of this repository, run

```sh
set -eu
lake build RationalAbc
out=$(mktemp -d)
mkdir -p "$out/Integration"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:${PROJECT11_LEAN_PATH:?set the original project search path}"
for unit in AuxiliaryPolynomial Elimination WittCoordinates Vanishing Predicates CoordinateSubstitution FactorMembership \
            Construction Contradiction FirstStage SecondStage PointWeights PolynomialBounds \
            LocalEstimateInputs LocalParameters LocalGeometry LocalWords LocalArithmetic TranslatedSpan LowWeightProjection GridShifts \
            GridBlocks ProjectionFactors CoefficientProjections LiftWeightBounds LiftThresholdBounds \
            LiftWordBounds CoordinateKernel BoxKernel \
            RelativeUpperBound RelativeLowerBound CellTrace UniformLiftScale ApproximateLifts \
            CellRepresentation ThresholdExtension CombineLocalBounds \
            LocalEstimate LengthBounds RawRules GeometricLengths Lifts UniformSelection WeightTransfer SubstitutionWeights RationalAbc; do
  lean -o "$out/Integration/$unit.olean" "Integration/$unit.lean"
done
```

Check the public theorem type and the axiom list. Record the two source revisions and any diagnostics. Even a successful integration still uses untranslated upstream mathematics.
