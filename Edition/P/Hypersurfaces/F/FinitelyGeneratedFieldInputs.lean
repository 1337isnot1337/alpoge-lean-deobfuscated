/- Reading edition
Combines valuation lifting, field extension results, polynomial branches, and monodromy
inputs to establish the required field property for finitely generated extensions of ℚ.
-/

import P.Hypersurfaces.L.LiftingValuationsAndAutomorphisms
import P.Hypersurfaces.V.ValuationFixedNormalHull
import P.Hypersurfaces.I.InertiaAndDiscriminantBounds
import P.AdditionalResults.F.FiniteExtensionPropertyTransfer
import P.Hypersurfaces.P.PolynomialBranchesOffFiniteSets
import P.Hypersurfaces.L.LocalSectionsAndFiberTransitivity
import P.Hypersurfaces.C.ConvexSectionsOfAffineCovers
import P.Hypersurfaces.P.PolynomialValuesOfFixedElements
import P.Hypersurfaces.P.PolynomialEvaluationAwayFromPoles
import P.Hypersurfaces.B.BoundedPermutationDetection
import P.Hypersurfaces.B.BoundedDegreeGaloisSpans
import P.Hypersurfaces.R.RationalFunctionClosureReduction
import P.Hypersurfaces.D.DescentOfAlgebraicConstants
import P.Hypersurfaces.F.FiniteHullAndConstantFieldDescent
import P.Hypersurfaces.F.FiniteContainmentByFieldAdjunction
import P.Hypersurfaces.I.IntegralChangesBetweenSmoothModels
import P.Hypersurfaces.F.FiniteStabilizersOfSmoothForms
import P.Hypersurfaces.F.FiniteDescentOfFormOrbits
import P.Hypersurfaces.I.IntegralFormOrbitFiniteness
import P.Hypersurfaces.V.ValuationIntegralityNumberFields
import P.Hypersurfaces.V.ValuationIntegralityConsequences

namespace SmoothHypersurfaces2

theorem field_and_counting_inputs : ArithmeticFinitenessSteps where
  hullInput := lift_valuation_and_automorphism
  hull := normal_hull_of_valuation_fixed
  hullReduction := finite_containment_over_rat
  finiteExtension := property_of_finite_extension
  firstInput2 := convex_cover_and_polynomial_branches
  localSections := local_sections_and_fiber_transitivity
  convexSections := convex_sections_of_local_sections
  monodromy := polynomial_values_of_fixed_elements
  generation := polynomial_evaluation_away_from_poles
  firstCompanionInput := finite_permutation_detection_bound
  companionExport2 := first_companion_of_galois_bounds
  constants := flatFrameDescent_of_imported
  irrational := descend_algebraic_constants
  companionReduction := descent_of_hull_and_companion
  finiteContainment := finite_containment_of_fg
  fromSubstitution := integral_change_of_good_reduction
  stabilizerCriterion := finite_stabilizer_of_smooth_form
  finiteFormOrbits := finite_form_orbits_of_finite_stabilizers
  generated := first_counting_condition_of_descent

theorem field_property_of_finite_generation : FinitelyGenInertiaFiniteness :=
  have h := field_and_counting_inputs.hull field_and_counting_inputs.hullInput
  field_and_counting_inputs.finiteContainment (field_and_counting_inputs.hullReduction (consequences_of_valuation_integrality valuation_integrality_facts) h) field_and_counting_inputs.finiteExtension (field_and_counting_inputs.companionReduction h
    (field_and_counting_inputs.companionExport2 h (field_and_counting_inputs.generation (field_and_counting_inputs.monodromy field_and_counting_inputs.firstInput2 (field_and_counting_inputs.convexSections field_and_counting_inputs.localSections)))
      field_and_counting_inputs.firstCompanionInput) (field_and_counting_inputs.constants field_and_counting_inputs.hullInput) field_and_counting_inputs.irrational)

end SmoothHypersurfaces2
