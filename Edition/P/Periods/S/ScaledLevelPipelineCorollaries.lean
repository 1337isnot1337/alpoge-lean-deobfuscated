/- Reading edition
Bundles every component proposition of the scaled level argument into one structure and
combines them to derive the integral point and Thue type corollaries.
-/

import P.Periods.C.ConcreteEstimateInterfaces

namespace PeriodLatticeRealization.ConcreteEstimates

structure ScaledLevelEstimates : Prop where
  theta_span_embedding : ThetaSpanEmbedding
  packed_mask_image_of_span : ThetaSpanEmbedding → ExistsPackedMaskImage
  packed_mask_compatible : ThetaSpanEmbedding → PackedMaskCompatible
  packed_mask_subtractive : ThetaSpanEmbedding → ExistsPackedMaskImage → PackedMaskCompatible → PackedMaskSubtractive
  exists_normal_torsion_kernel : NormalTorsionKernel
  normalized_height_independent : NormalizedHeightIndependent
  compare : ThetaSpanEmbedding → HeightComparison3
  fixed_height_rules : PackedMaskCompatible → NormalizedHeightIndependent → HeightComparison3 → FixedHeightRules
  effective_enlarged_height_transfer : ExistsPackedMaskImage → PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → EffectiveEnlargedHeightTransfer
  eightfold_retraction_holds : EightfoldRetraction2
  determining_projection_exists : ExistsPackedMaskImage → PackedMaskCompatible → PackedMaskSubtractive → DeterminingProjectionExists
  projection_restriction : ProjectionRestriction
  shift_height_growth : ShiftHeightGrowth
  determining_orbit_consequences : PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → DeterminingOrbitConsequences
  residue_congruence_rigidity : ResidueCongruenceRigidity
  prime_chart_exceptional_point_bound : BadPrimesBounded
  level_scaling_of_components : PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → ShiftHeightGrowth → DeterminingOrbitConsequences → ResidueCongruenceRigidity → BadPrimesBounded →
    LevelScaling
  final_height_bound_of_rules : FixedHeightRules → EffectiveEnlargedHeightTransfer → DeterminingProjectionExists → ProjectionRestriction → LevelScaling → FinalHeightBound
  vanishing_section_exists : VanishingSectionExists
  patchState : VanishingSectionExists → DenseOrbitUnramified
  inside : VanishingSectionExists → SubsystemIsogenyLift
  exists_theta_uniformization2 : ThetaUniformizationExists
  law_exists : LawExists
  quartic_law_of_components : ThetaSpanEmbedding → ExistsPackedMaskImage → PackedMaskCompatible → QuarticFormLawMatch
  point_heights_of_theta_law : QuarticFormLawMatch → PointThetaCorrespondence
  dense_orbit_determines : QuarticFormLawMatch → DenseOrbitDetermines
  endomorphism_lifts : EndomorphismLifts
  good_reduction_away_from : GoodReductionAwayFrom2
  classical_theta_null_height : ClassicalThetaNullHeight
  projective_support_fibers : CanonicalHeightLimitExists
  cmFieldPropertiesProof : PackedMaskCompatible → NormalTorsionKernel → NormalizedHeightIndependent → HeightComparison3 → FixedHeightRules → ThetaUniformizationExists → LawExists → QuarticFormLawMatch →
    PointThetaCorrespondence → CanonicalHeightLimitExists → NumberFieldHeights4.CanonicalHeightExists
  named : NumberFieldHeights4.CanonicalHeightExists → NormalizedHeightIndependent → FixedHeightRules → EffectiveEnlargedHeightTransfer → EightfoldRetraction2 → BadPrimesBounded → FinalHeightBound →
    DenseOrbitUnramified → SubsystemIsogenyLift → ThetaUniformizationExists → LawExists → QuarticFormLawMatch → PointThetaCorrespondence → DenseOrbitDetermines → EndomorphismLifts → GoodReductionAwayFrom2 →
    ClassicalThetaNullHeight → FinalBoundProperties
  sizes : TranscendenceBasisAlgSize
  monotone : MonotoneBoundClasses

theorem ScaledLevelEstimates.integral_thue_of_pipeline (h : ScaledLevelEstimates) : IntegralAndThueCorollaries :=
  have ex := h.packed_mask_image_of_span h.theta_span_embedding
  have un := h.packed_mask_compatible h.theta_span_embedding
  have co := h.compare h.theta_span_embedding
  have hStep := h.fixed_height_rules un h.normalized_height_independent co
  have pa := h.effective_enlarged_height_transfer ex un h.exists_normal_torsion_kernel hStep
  have hPair := h.quartic_law_of_components h.theta_span_embedding ex un
  have wo := h.cmFieldPropertiesProof un h.exists_normal_torsion_kernel h.normalized_height_independent co hStep h.exists_theta_uniformization2 h.law_exists hPair (h.point_heights_of_theta_law hPair) h.projective_support_fibers
  ⟨wo, h.named wo h.normalized_height_independent hStep pa h.eightfold_retraction_holds h.prime_chart_exceptional_point_bound
    (h.final_height_bound_of_rules hStep pa (h.determining_projection_exists ex un (h.packed_mask_subtractive h.theta_span_embedding ex un)) h.projection_restriction
      (h.level_scaling_of_components un h.exists_normal_torsion_kernel hStep h.shift_height_growth (h.determining_orbit_consequences un h.exists_normal_torsion_kernel hStep) h.residue_congruence_rigidity h.prime_chart_exceptional_point_bound))
    (h.patchState h.vanishing_section_exists) (h.inside h.vanishing_section_exists) h.exists_theta_uniformization2 h.law_exists hPair (h.point_heights_of_theta_law hPair) (h.dense_orbit_determines hPair)
    h.endomorphism_lifts h.good_reduction_away_from h.classical_theta_null_height, h.sizes, h.monotone⟩

end PeriodLatticeRealization.ConcreteEstimates
