/- Reading edition
Combines the divisor equality and auxiliary geometric hypotheses to establish the
induction steps for the constructed resolution data.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepCompatibilityFromTowerData
import R.AdditionalResults.B.BoundaryStepHypothesesAssembly
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.R.ResolutionRefinementTowerCompatibility
import R.AdditionalResults.R.RefinedAlgorithmTowerCompatibility
import R.AdditionalResults.C.CoordinateCoverTowerCompatibilityPart2
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem induction_steps_of_divisor_eq
    (hres : BlowupRestrictionProperty.{u})
    (hIdx8 : BoundaryStepCompatibility.BoundaryStepHypotheses hres)
    (hG : ResolutionBlowupHypotheses.{u}) :
    (resolutionComponents hres).IsValid where
  lowerStep2 := boundary_prefix_compatibility hres hIdx8
  lowerStepAux := boundary_index_shift_compatibility hres hIdx8
  upperStep := fun n A L hspec =>
    RefineTowerCompatibility.refine_algorithm_tower_compatible hG hres n A L hspec
  chainStep := CoordinateCoverCompatibility.combine_bounded_order_tower_compat hres

theorem resolution_induction_steps
    (hres : BlowupRestrictionProperty.{u}) :
    (resolutionComponents hres).IsValid :=
  induction_steps_of_divisor_eq hres
    (boundary_step_hypotheses_hold hres)
    resolution_blowup_hypotheses.{u}

end SchemeGeometry
