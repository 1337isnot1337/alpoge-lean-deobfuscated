/- Reading edition
Packages the implication toward ℓ-adic Lie span containment and combines many height,
stabilizer and torsion inputs to derive the uniform period witness bound.
-/

import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.C.CharacteristicPolynomialPairingStatements

set_option autoImplicit false
namespace PureShimura2.GeometricPointStabilizers
variable (S : Scheme2)
def LAdicSpanReduction : Prop := Ext S → TorusDecompositionFacts → LogarithmExistence → PrimitiveProjectionPairStatement → LieSpanFullOrReducible S → LAdicLieSpanContains S
theorem uniform_period_witness_bound_of_inputs (x : Ext S) (ty : TorusDecompositionFacts) (exceptionRateNNReal : combinedStabilizerBound S) (is : LinearDescentOfTrivialTorsionFiber S) (rk : LAdicLieSpanContains S) (co : uniformLevelBound) (en : indexedSchemeStabilizerBound S) (pa : StabilizerBoundImplication S) (re : reductionToFiniteFamilyBounds S)
    (a : EffectiveLieBound.ExtImpliesSplitPrimes S) (b : EffectiveLieBound.ExtImpliesIdempotentBounds S) (c : EffectiveLieBound.ExtImpliesLocalDataBounds S) (d : EffectiveLieBound.ChartAnalyticityImplication S) (e : EffectiveLieBound.ZetaZerosReduction S) (f : EffectiveLieBound.FieldEnlargementReduction S) (g : EffectiveLieBound.UniformPeriodBoundReduction S)
    (h : EffectiveLieBound.MainImplication7 S) (i : EffectiveLieBound.SecondAssemblyReduction S) : E.uniformPeriodWitnessBound S :=
  have j := EffectiveLieBound.baseChange_of_component_inputs S a b c d e f g h i x rk ty
  re x ty exceptionRateNNReal j.1 (pa is j.2 co en)
end PureShimura2.GeometricPointStabilizers
