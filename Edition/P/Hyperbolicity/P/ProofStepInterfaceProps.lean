/- Reading edition
Defines the propositions that state each major step of the argument as an implication
between named hypotheses, so that intermediate results can be stated and composed
separately.
-/

import P.Hyperbolicity.W.WeightEnvelopesAndPeriodFrames

namespace ArithmeticCore.Hyperbolic2.Log2

def FrameExistenceStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties

def MetricMatrixExistsStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties → MetricMatrixExists

def FormRepresentationInputStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput

def DiscRescalingEstimatesStep : Prop := GramExistenceAndDeterminantChange → FormRepresentationInput → DiscRescalingEstimates

def DiscValueFrameStep : Prop := DiscBezoutIdentity → DiscIdempotentTrivialization → UniformRescaledDiskFrames

def LimitClosureStep : Prop := ConeGeometry3 → PairFrameProperties → RegularDiskLimitClosure

def SmallPenaltyMaximizerExistenceStep : Prop := holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → ConeGeometry3 → DiscEnergyMeanValueBound → PairFrameProperties → FormRepresentationInput → DiscRescalingEstimates →
    UniformRescaledDiskFrames → RegularDiskLimitClosure → SmallPenaltyMaximizerExistence

def RegularityStep : Prop := GramExistenceAndDeterminantChange → DiscEnergyMeanValueBound → DiscRescalingEstimates → Regular2

def CertificateStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties → FormRepresentationInput → Certificate

def CorrectionBoundStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → PositiveMatrixSpectralFactorization → LogHermitianFormLeviLowerBound → PairFrameProperties → FormRepresentationInput →
    Certificate → AdmissibleWeightDiskFrameBounds

def PolynomialFlowStep : Prop := ConeGeometry3 → UniformAnalyticFieldDeformation

def ConeChartConsequencesStep : Prop := UniformAnalyticFieldDeformation → Consequences2

def WeightedDiscVariationBoundStep : Prop := diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → WeightedDiscVariationBound

def NearMaximizerWeightLowerBoundStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → ConeGeometry3 → GaussianWitnessBoundaryNormalization → RescaledEnergyVariationBound →
    EnergyVariationCorrection → PairFrameProperties → FormRepresentationInput → HeightEstimates3 → AdmissibleWeightDiskFrameBounds → Consequences2 → WeightedDiscVariationBound →
    NearMaximizerWeightLowerBound

def PotentialLowerBoundOfRegular : Prop := GramExistenceAndDeterminantChange → RescaledDiscFrameExistence → DiscRescalingEstimates → UniformRescaledDiskFrames → SmallPenaltyMaximizerExistence → Regular2 → NearMaximizerWeightLowerBound →
    AdmissiblePotentialLowerBound

def AdmissibleWeightStabilityStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → PairFrameProperties → FormRepresentationInput → AdmissibleWeightStability

def AdmissibleWeightMinorantStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → SmallTransversePerturbation → FormRepresentationInput → AdmissibleWeightStability → AdmissibleWeightMinorant

def StrictMinorantStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → FormRepresentationInput → AdmissibleWeightStability → AdmissibleWeightMinorant → StrictMinorantOfLocalApproximation

def ChartEnvelopeViscosityStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → ConeGeometry3 → TensorValuationExtension → FormRepresentationInput → AdmissibleWeightStability → StrictMinorantOfLocalApproximation →
    ChartEnvelopeViscosityCondition

def LocalBoundFromConstantEntireCurvesStep : Prop := GramExistenceAndDeterminantChange → ConeGeometry3 → LocalBoundOfConstantEntireCurves

def PolynomialGrowthLowerLengthStep : Prop := leviFormCalculus → diskGreenFormulas → GramExistenceAndDeterminantChange → PairFrameProperties → LowerLengthBoundOfPolynomialGrowth

def PeriodWeightExistenceStep : Prop := holomorphicMeanValueAndMontel → GramExistenceAndDeterminantChange → RootMonodromy → PairFrameProperties → MetricMatrixExists → AdmissibleWeightStability →
    AdmissiblePotentialLowerBound → ChartEnvelopeViscosityCondition → PeriodWeightExistence

end ArithmeticCore.Hyperbolic2.Log2
