/- Reading edition
Combines the chosen principalization algorithm and its compatibilities to show the affine
rule resolves, then obtains a global resolution of reduced finite type schemes over
characteristic zero fields.
-/

import Mathlib
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.R.RadicalOfRestrictedBoundaryProduct
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.C.CentersLieInSingularLocus
import R.AdditionalResults.A.AffineEmbeddingWithZeroCoordinate
import R.AdditionalResults.D.DroppedComponentsTopology
import R.AdditionalResults.P.PrincipalizationSupportAndStrictTransforms
import R.AdditionalResults.A.AffineSpaceSmoothnessAndEmptyBoundary
import R.AdditionalResults.A.AffineResolutionStageConditions
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.G.GenericPointsAlongResolutionStages
import R.AdditionalResults.A.AffineResolutionBoundaryAndSingularLocus
import R.AdditionalResults.G.GlobalizingAffineResolutionRules
import R.AdditionalResults.A.AffineResolutionRuleFromPrincipalization
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.S.StableAffineEmbeddingEquivalence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem chosen_affine_rule_is_resolution (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    IsResolutionSequence k Y p (chosenAffineResolutionRule k Y p) := by
  have hiso : AffineComponentsInCenterOpen chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth :=
    affine_center_open_of_embedded_open chosenPrincipalization.{u}
      chosen_components_in_center_open
  have hAux : AlgDroppedSmooth chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth :=
    principalization_embedding_condition chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth
  have hAlgorithmCompat : AlgInducedSingularCompatible chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth chosen_affine_total_steps_blowups :=
    chosen_alg_induced_singular_compat
  show IsResolutionSequence k Y p
    (affineResolutionAlgorithm chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth chosen_affine_total_steps_blowups k Y p)
  exact isResolution_of_algorithm_hypotheses chosenPrincipalization.{u} affine_embedding_avoiding_components
    affine_space_empty_boundary_snc affine_space_projection_smooth chosen_affine_total_steps_blowups
    (alg_final_strict_ideal_top chosenPrincipalization.{u}
      chosen_principalization_requirements affine_embedding_avoiding_components affine_space_empty_boundary_snc
      affine_space_projection_smooth)
    hAux
    (affine_resolution_generic_points chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    hAlgorithmCompat
    (principalization_embedding_consequence chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    (alg_dropped_components_off_boundary chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    (affine_boundary_of_embedding_facts chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth hiso hAux
      chosen_affine_total_steps_blowups hAlgorithmCompat)
    (affine_resolution_center_conditions chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    (affine_resolution_stage_smoothness chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    (affine_resolution_boundary_conditions chosenPrincipalization.{u} affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth)
    restricted_boundary_radical_property blowup_properness_holds k Y p

theorem global_resolution_exists :
    existsFunctorialResolution.{u} :=
  global_resolution_exists_from_algorithm chosenPrincipalization.{u}
    affine_embedding_avoiding_components affine_space_empty_boundary_snc affine_space_projection_smooth
    chosen_principalization_requirements
    chosen_principalization_blowups
    chosen_affine_total_steps_blowups
    stable_affine_embedding_equivalence
    chosen_affine_rule_is_resolution

theorem resolution_of_singularities :
    existsWeakResolution.{u} := by
  obtain ⟨R, hR, _, _⟩ := global_resolution_exists.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).finalMap, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end SchemeGeometry
