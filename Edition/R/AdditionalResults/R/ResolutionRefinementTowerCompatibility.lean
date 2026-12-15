/- Reading edition
Combines boundary refinement inputs to obtain resolution blowup hypotheses and promotes
bounded order tower compatibility to compatibility of the refined algorithm.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.R.ResolutionInputHypothesisBundles
import R.AdditionalResults.B.BoundaryInputsForTowerRefinement
import R.AdditionalResults.R.ResolutionHypothesisPackages
import R.AdditionalResults.B.BlowupHypothesisResultsAssembly
import R.AdditionalResults.S.StrictTransformComponentsGenericPoints
import R.AdditionalResults.B.BoundaryIntersectionComponentTransforms
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem BoundaryRefinement.boundary_refinement_inputs : BoundaryRefinement.Inputs.{u} where
  resolutionSpec := strict_intersection_component_lift
  boundary4 := strict_transform_component_generic_point

theorem resolution_blowup_hypotheses : ResolutionBlowupHypotheses.{u} :=
  resolutionBlowupHypotheses_of_results
    (BlowupHypothesisResults.of_boundary_monomial
      (BoundaryCase.boundary_hypotheses_of_inputs
        (BoundaryRefinement.to_tower_refinement_inputs
          BoundaryRefinement.boundary_refinement_inputs)))

theorem refine_algorithm_tower_compatibility
    (hres : BlowupRestrictionProperty.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  BoundaryRefinement.refine_algorithm_tower_compatible
    BoundaryRefinement.boundary_refinement_inputs hres n A B hspec

end SchemeGeometry

end
