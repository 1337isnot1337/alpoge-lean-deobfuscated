/- Reading edition
Assembles the chain of derived hypotheses to conclude the Riemann hypothesis from the
positive path hypothesis and an input assumption, then discharges the former using its
proof.
-/

module
public import P.ZeroEstimates.L.LimitDataFromInputs
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.P.PositivePathHypothesisStatement
public import P.ZeroEstimates.P.PositivePathHypothesisProof
public import P.ZeroEstimates.S.SieveBoundFromPositivePath
public import P.ZeroEstimates.S.ScaledHasBoundTransfer
public import P.ZeroEstimates.U.UnitIndexedHasMonotonicity
public import P.ZeroEstimates.S.ScaleWindowFromIndicatorBound
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale
public import P.ZeroEstimates.T.ThreeHypothesesAssembly
public import P.ZeroEstimates.N.NodeLabelMixingAndBoxSumAssembly
public import P.ZeroEstimates.G.GridStepFunctionLemmas
public import P.ZeroEstimates.P.PrimeSumSquareReplacement
public import P.ZeroEstimates.P.PrimeSumIntegralComparison
public import P.ZeroEstimates.R.RiemannHypothesisFromGapBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem riemannHypothesis_of_positivePath (hBase41 : positivePathHypothesis) (hI : FieldTheoryInputs2) : RiemannHypothesis := by
  have hBaseCond : ParameterizedProfileApproximation := sieveBound_of_positivePath hBase41
  have hValid : IntervalProfileApproximation := derived_main hBaseCond
  have hStep : BandApproximantExists := main_of_constant_bound (scaleWindowBound_of_indicatorBound hValid)
  have hCombined : InductiveDepthStep := main_target_of_three_hypotheses hValid (unitBound_of_sieveBound hBaseCond) hBaseCond
  refine riemannHypothesis_of_boxKernelGap fun δ _ hδ => boxKernelGap_of_truncatedBound (by linarith) ?_
  exact smoothed_prime_bound_of_hypotheses (nonempty_of_inputs hI) hStep hCombined (combined_box_estimate hStep) (derived_from_shear hStep) δ hδ

theorem riemannHypothesis_of_inputs (hI : FieldTheoryInputs2) : RiemannHypothesis :=
  riemannHypothesis_of_positivePath positivePathHypothesis_holds hI

end ZeroEstimates
