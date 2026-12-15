/- Reading edition
Assembles previously established height, algebraicity and finiteness inputs into the
top-level Jacobian and lattice bound statement for a given growth function.
-/

import P.SpecialPoints.U.UniformityFromSpecialSetGeometry
import P.SpecialPoints.C.ConeMembershipAndChartReduction
import P.SpecialPoints.S.SlotDegreeNumericBound
import P.SpecialPoints.A.AlgebraicPointsOnConstructibleSets
import P.SpecialPoints.I.ImportedThetaModelComparison
import P.SpecialPoints.M.MainTheoremAssemblyFromAxioms
import P.SpecialPoints.O.OptimalBoundsUnderCoordinateChanges
import P.SpecialPoints.A.AnalyticLiftContinuationOnDisc
import P.SpecialPoints.H.HomogeneousMapInverseTransfer
import P.SpecialPoints.T.ThetaChartInverseFromHeightInputs
import P.SpecialPoints.O.OrbitVanishingAssembly
import P.SpecialPoints.H.HomogeneousDegreeCutoffArgument

set_option autoImplicit false
namespace PureShimuraBounds2.Closure3
open FinitenessBranchBridge PureShimuraBounds2.F.everyAtom
theorem general_statement (o : Hypotheses) (F : ℕ → ℕ) (ok : ReductionInputs F) : UniformExplicitBoundsForm := right2.top (toFamily2 o) K.everyAtom.kerFixedField K.everyAtom.complex_equivalence_extension
  (PureShimuraBounds2.F.entriesBounded_frame_mul (smul_up_eq_self o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (local_expansion_closure o) (component_bounds_transfer o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) (local_analytic_frame_coordinates o)
    (PureShimura2.negStep.M.bound_of_inputs (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_lie_consequence o) (theta_algebraicity_from_torsion o) (special_sets_and_minimal_closure o) (special_closure_of_analytic_curve o))) Coordinates3.imported_model_basepoint_transfer
  (Coordinates3.inv2 (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_expansion_chart_bound o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o))
  (right2.joint_consequence_of_inputs (chart_bound_scale o) (Transport3.finiteness6 (defining_matrix_height_bound3 o) (finiteness_z_branch_statement o) (canonical_heights_finiteness o)) Transport3.homogeneous_map_inverse_transfer AnalyticLiftContinuation.hGlb AnalyticLiftContinuation.preserves_pairing_of_additivity ThetaConstants.polynomial_fiber_bounds ThetaConstants.growthBound_scale)
  (CoordinateBoundTransfer.component_bounds_assembly DegreeCutoffArgument.hIL (OrbitVanishing.orbit_vanishing_of_inputs DegreeCutoffArgument.hIL)) F ok
end PureShimuraBounds2.Closure3
