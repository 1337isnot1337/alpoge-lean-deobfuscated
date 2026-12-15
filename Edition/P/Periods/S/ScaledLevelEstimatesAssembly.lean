/- Reading edition
Assembles the individual concrete estimates into the bundled scaled-level estimate package
and derives the integral and Thue-type corollaries from it.
-/

import P.Periods.S.ScaledLevelPipelineCorollaries
import P.Periods.T.ThetaSpanEmbeddingProof
import P.Periods.S.StageSlotSpanningSections
import P.Periods.P.PackedMaskCompatibility
import P.Periods.P.PackedMaskSubtractivity
import P.Periods.N.NormalCoreTorsionKernelBound
import P.Periods.E.EmbeddingIndependentNormalizedHeight
import P.Periods.F.FrameHeightComparison
import P.Periods.F.FixedCellHeightRules
import P.Periods.I.IsometricHeightTransfer
import P.Periods.E.EightfoldSymplecticRetraction
import P.Periods.D.DeterminingProjectionExistence
import P.Periods.R.RationalProjectionRestriction
import P.Periods.S.ShiftHeightGrowthBounds
import P.Periods.D.DeterminingOrbitConsequences
import P.Periods.R.ResidueCongruenceRigidity
import P.Periods.P.PrimeExceptionalSetBounds
import P.Periods.L.LevelScalingAssembly
import P.Periods.F.FinalHeightBoundAssembly
import P.Periods.V.VanishingSectionExistence
import P.Periods.O.OrbitSpanAndBoundedFibers
import P.Periods.P.PeriodMapScalingFacts
import P.Periods.S.ScaledThetaUniformization
import P.Periods.M.ModelLawExistence
import P.Periods.Q.QuarticThetaFormLaw
import P.Periods.C.ChartCoordinateTransport
import P.Periods.D.DenseOrbitDetermination
import P.Periods.E.EndomorphismLiftsToLattice
import P.Periods.G.GoodReductionAwayFromPrimes
import P.Periods.C.ClassicalThetaNullHeightBound
import P.Periods.T.ThetaHeightQuadraticLimit
import P.Periods.C.CanonicalHeightExistence
import P.Periods.E.ExplicitInequalityAssembly
import P.Periods.C.ComputableIteratedFinalBound
import P.Periods.B.BoundClassMonotonicity

namespace PeriodLatticeRealization.ConcreteEstimates

theorem rounding_balance_identity : ScaledLevelEstimates :=
  ⟨theta_span_embedding, packed_mask_image_of_span, packed_mask_compatible, packed_mask_subtractive, exists_normal_torsion_kernel,
    normalized_height_independent, heightComparison_holds, fixed_height_rules, effective_enlarged_height_transfer, eightfold_retraction_holds,
    determining_projection_exists, projection_restriction, shift_height_growth, determining_orbit_consequences, residue_congruence_rigidity,
    prime_chart_exceptional_point_bound, level_scaling_of_components, final_height_bound_of_rules, vanishing_section_exists, patchState,
    inside_of_cutoff, exists_theta_uniformization2, law_exists, quartic_law_of_components, point_heights_of_theta_law,
    dense_orbit_determines, endomorphism_lifts, good_reduction_away_from, classical_theta_null_height, projective_support_fibers,
    cmFieldPropertiesProof, main_of_estimates, transcendenceBasisAlgSize_holds, estimates_hold⟩

theorem integral_thue_of_pipeline : IntegralAndThueCorollaries :=
  rounding_balance_identity.integral_thue_of_pipeline

end PeriodLatticeRealization.ConcreteEstimates
