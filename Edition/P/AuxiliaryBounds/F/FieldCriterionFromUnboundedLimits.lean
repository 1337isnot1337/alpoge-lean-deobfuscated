/- Reading edition
Derives estimates for positive δ below one half from unbounded Galois limit data and
combines them to establish the general field criterion.
-/

module
public import P.AuxiliaryBounds.U.UnboundedGaloisLimitData
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.D.DegreeScaledConstantInstance
public import P.AuxiliaryBounds.P.PositivePathProfileApproximation
public import P.AuxiliaryBounds.I.IntervalApproximationFromRationalFamilies
public import P.AuxiliaryBounds.P.PolynomialScaleWindowReduction
public import P.AuxiliaryBounds.R.RegularizedHeightPropagation
public import P.AuxiliaryBounds.G.GridBandApproximantsFromIntervals
public import P.AuxiliaryBounds.M.MainTheoremFromComponents
public import P.AuxiliaryBounds.I.IndependentResidueLabelsAndMixedSums
public import P.AuxiliaryBounds.P.PerturbationBoundFromHypotheses
public import P.AuxiliaryBounds.C.CapThresholdTruncatedRectangle
public import P.AuxiliaryBounds.C.ComponentsImplyMainBoundAssembly
public import P.ZeroEstimates.S.ShiftedPrimeSumUpgrade
public import P.ZeroEstimates.G.GaloisPrimeBoundConsequence
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2

theorem estimate_of_unbounded_limit_data (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : HasUnboundedLimitData L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareTruncatedKernelBound (frobeniusShare L) (splitPrimes L) δ := by
  have hBaseCondition : ParameterizedProfileApproximation L := sieveBound_of_positivePath (positivePathHypothesis_holds (L := L))
  have hValid : IntervalProfileApproximation L := derived_main hBaseCondition
  have hClosed : BandApproximantExists L := main_of_constant_bound (scaleWindowBound_of_indicatorBound L hValid)
  have hComplete : InductiveDepthStep L := quantitative_bound_of_three_estimates hValid (prime_estimate_of_reduction_estimate L hBaseCondition) hBaseCondition
  intro δ hDeltaNonneg hδ
  exact smoothed_prime_bound_of_hypotheses (L := L) hw hClosed hComplete (quantitative_estimate_of_height_bound (L := L) hClosed) (derived_from_shear (L := L) hClosed)
    (LowerBound.cap_estimates_of_band_approximant (L := L) hClosed) δ hDeltaNonneg hδ

theorem field_criterion_of_main_hypotheses (h : MainHypotheses) : dedekindZeroFreeRightOfHalf :=
  target_of_galois_prime_bounds fun L _ _ _ δ hDeltaNonneg hδ =>
    primeSumBound_of_weakBound (frobeniusShare_isShare L) hDeltaNonneg hδ.le
      (estimate_of_unbounded_limit_data L (unbounded_limit_data_of_hypotheses h L) δ hDeltaNonneg hδ)

end ZeroEstimates.Field.Quantitative2
