/- Reading edition
Combines validity of the resolution components, openness of components in centers and
Noetherianity of affine levels to construct an affine blowup sequence rule from
principalization.
-/

import Mathlib
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.I.InducedAlgorithmBaseChangeCompat
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.F.FlatDescentOfBlowupSequencesPart2
import R.AdditionalResults.L.LocalSmoothLiftsAcrossClosedImmersions
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.S.SeparationOfComponentsInBlowupCenters
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.V.VanishingIdealCenterAxioms
import R.AdditionalResults.V.VanishingIdealLocalAgreementLaws
import R.AdditionalResults.I.InductiveBuilderClosedImmersionPushforward
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepHypothesesAssembly
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionInductionStepAssembly
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.S.SmoothCenterRadicalProof
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.A.AffineEmbeddingWithZeroCoordinate
import R.AdditionalResults.A.AffineSpaceSmoothnessAndEmptyBoundary
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.R.ResolutionSequenceValidity

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem resolution_components_valid :
    (resolutionComponents blowup_restriction_property.{u}).IsValid :=
  resolution_induction_steps blowup_restriction_property

noncomputable abbrev chosenPrincipalization : PrincipalizationAlgorithm.{u} :=
  principalizationAlgorithm blowup_restriction_property smooth_center_radical_holds.{u}

theorem affine_center_open_of_embedded_open (A : PrincipalizationAlgorithm.{u}) (h : InducesOpenComponentUnions.{u} A) :
    AffineComponentsInCenterOpen.{u} A affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth := by
  intro k _ _ Y hpProp _ _ _ _ i hi
  exact h k Y hpProp
    (affineEmbeddingDatum affine_embedding_avoiding_components affine_space_empty_boundary_snc
      affine_space_projection_smooth k Y hpProp) i hi

theorem chosen_vanishing_ideal_conditions :
    IdentityPullback.ComponentSeparationHypotheses IdentityPullback.vanishingIdealAssignment.{u} chosenPrincipalization.{u} := by
  have h : IdentityPullback.closedSetVanishingIdeal.{u} = IdentityPullback.vanishingIdealAssignment.{u} := by
    funext X T
    rw [IdentityPullback.vanishing_ideal_assignment_apply]
    rfl
  have h2 := IdentityPullback.embedded_generic_point_properties chosenPrincipalization.{u}
  rwa [h] at h2

theorem chosen_components_in_center_open :
    InducesOpenComponentUnions.{u} chosenPrincipalization.{u} :=
  IdentityPullback.principalization_component_separation IdentityPullback.vanishing_ideal_is_local.{u}
    blowup_restriction_property.{u} resolution_components_valid smooth_center_radical_holds.{u}
    chosen_vanishing_ideal_conditions.{u}

theorem chosen_principalization_blowups :
    inducesBlowups chosenPrincipalization.{u} :=
  inducesBlowups_of_openComponents chosenPrincipalization.{u}
    chosen_components_in_center_open

theorem chosen_affine_total_steps_blowups :
    affineTotalStepsAreBlowups chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth :=
  affine_total_steps_are_blowups chosenPrincipalization.{u} affine_embedding_avoiding_components
    affine_space_empty_boundary_snc affine_space_projection_smooth
    (affine_center_open_of_embedded_open chosenPrincipalization.{u}
      chosen_components_in_center_open)
    (affine_levels_noetherian chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    blowup_restriction_property

theorem chosen_principalization_requirements : PrincipalizationRequirements chosenPrincipalization.{u} :=
  principalization_requirements blowup_restriction_property resolution_components_valid
    smooth_center_radical_holds
    (pushforward_of_valid_builder (resolutionComponents blowup_restriction_property) resolution_components_valid)

noncomputable def chosenAffineResolutionRule : AffineBlowupSequenceRule.{u} :=
  affineResolutionAlgorithm chosenPrincipalization.{u} affine_embedding_avoiding_components
    affine_space_empty_boundary_snc affine_space_projection_smooth chosen_affine_total_steps_blowups

end SchemeGeometry
