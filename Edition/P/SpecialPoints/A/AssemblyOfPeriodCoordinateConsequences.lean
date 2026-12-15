/- Reading edition
Combines the arithmetic environment, domain estimates and iteration count bounds to derive
conditional consequences of the period coordinate hypotheses.
-/

import P.SpecialPoints.L.LevelThreeIndexAndComponentGrowth
import P.SpecialPoints.S.SymmetryOfDomainProductCoordinates
import P.SpecialPoints.S.ScaleBoundsForLevelThreeEstimates
import P.SpecialPoints.B.BoundedDomainPowersAndArithmeticInputs
import P.SpecialPoints.A.AckermannControlOfExplicitTowers
import P.SpecialPoints.L.LieSubalgebraBoundsForDomainPowers
import P.SpecialPoints.G.GenericPointsForDomainPowers
import P.SpecialPoints.H.HermitianDomainBasepointInvariance
import P.SpecialPoints.I.IterationCountsFromDomainIrreducibility
import P.PureShimura.E.EigenvalueBoundsWithAckermannControl
import P.PureShimura.I.IntegerBasisWithFastGrowthBounds
import P.SpecialPoints.T.TransportModelsBetweenBasePoints
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds
import P.SpecialPoints.C.CommensurableComponentTransfer
import P.SpecialPoints.F.FormsClosureAndOrbitTransfer
import P.SpecialPoints.B.BoundedEqualityExpansionProof
import P.SpecialPoints.U.UniformityFromSpecialSetGeometry

set_option autoImplicit false
namespace PureShimuraBounds2.U.everyAtom
open FinitenessBranchBridge PureShimuraBounds2.K
variable (o : Hypotheses)
include o

theorem norm_sq_variation_bounds : PureShimura2.BoundedEquationFamily.Environment :=
  ⟨theta_height_parallelogram_bounds4 o, primary_structure_derived o, auxiliary_estimate_input o, combined_primary_estimate o, frame_product_expansion_norm_bounds o, binary_polynomial_input o, dyadic_theta_dependence4 o, dyadic_dependence_extension2 o, unramified_discriminant2 o,
    paired_flag_transfer o, base_frame_input o, height_bridge_frame_statement o, canonical_heights_finiteness o, polynomial_perturbation_bounds o, energy_valuation_bounds o, finiteness_input_fact2 o, finiteness_lie_consequence o, lie_domain_transport_by_isomorphism o,
    special_point_countability_and_density o, level_three_special_set_description o, n_side_input o, finitely_generated_base o, theta_algebraicity_from_torsion o, local_expansion_closure o, adapted_polynomial_basis2 o, quadratic_projection_bound o, finiteness_branch_fact o,
    component_bounds_transfer o, local_expansion_product o, automorphic_closed_set_criterion2 o, bounded_coordinate_descent2 o, local_analytic_frame_coordinates o, localExpansion_main o, numerical_bounds2 o, aux_generator_chart_place o,
    aux_generator_comparison o, bounded_symplectic_diagonalization3 o⟩
omit o in
theorem defectIdeal : LatticeIndexBound := SupportingConsequences.defectIdeal K.everyAtom.polynomial_matrix_degree_bounds K.everyAtom.kerFixedField K.everyAtom.coordinate_height_transfer K.everyAtom.complex_equivalence_extension K.everyAtom.complex_fiber_witnesses
theorem selectByKeyOrder : BoundedAuxiliaryPolynomial := fun _ ok =>
  have v := norm_sq_variation_bounds o
  have s := combine_domain_arithmetic_inputs v.ch (projective_theta_image_invariance2 o) v.lv v.hDistLe6 v.algRoot (key_consistency o)
  isDefinedAtLevel.level_three_bound_of_box_bound GrowthBounds.smul_up_eq_self (key_consistency o) v.lv v.algRoot v.hOrderAux v.coordForm defectIdeal K.everyAtom.complex_equivalence_extension K.everyAtom.kerFixedField scale2 s (homogeneous_product_equation_bound (F.everyAtom.smul_up_eq_self o) defectIdeal K.everyAtom.complex_equivalence_extension K.everyAtom.kerFixedField)
    (TensorSeparationAndDefect.assemble_left_intermediate_consequence GrowthBounds.smul_up_eq_self v.hDistLe6 v.algRoot v.al v.t0 v.energyBounds v.hBlock5 s CoordPolynomial.product_special_dimension_bound (low v) CoordPolynomial.exists_generic_tuple_dimension_bound) ok.inducedMap.1 (isDefinedAtLevel.boxFinset (F.everyAtom.toFamily2 o) (F.everyAtom.survives o) ok)
theorem combine_period_coordinate_bounds : ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → AckermannComponentBoundsForm :=
  have v := norm_sq_variation_bounds o
  adjoin_eq_top_of_tower_generators GrowthBounds.smul_up_eq_self v.lv v.spec defectIdeal K.everyAtom.complex_equivalence_extension (selectByKeyOrder o) (CoordPolynomial.iteration_count_bound v.al v.lv) (combine_level_three_scale_bounds v (local_expansion_chart_bound o) GrowthBounds.smul_up_eq_self)
    (finiteIndex (B.transfer_from_equality_expansion v.lv v.coordForm (B.EqualityExpansion.exists_bezout_on_zero_locus v.n1 (approximate_quadratic_form_principle2 o) (height_bridge_theta_consequence o) v.tensor2 v.p2 v.lv v.overflow_le_bucket_capacity v.map_arithmeticAction2 v.al v.algRoot v.finiteIndex v.ho v.hOrderAux v.coordForm v.sp
      v.hDistLe6) (B.FormAlgebra.cut_out_orbit_transfer v.lv v.fr))) CoordPolynomial.basepoint_invariance
theorem twoVarietyResultProof : ∀ F, ReductionInputs F → PeriodCoordinatesSatisfyDomain F → importedTwoVarietyStatement :=
  have v := norm_sq_variation_bounds o
  G.top v.n1 v.tensor2 (key_consistency o) v.lv v.map_arithmeticAction2 v.algRoot v.hOrderAux v.fr v.coordForm v.ho v.al K.everyAtom.kerFixedField (F.everyAtom.toFamily2 o) (F.everyAtom.survives o) PureShimura2.FiniteCoords.PeriodDomainPowers.relation_consequence_of_bounds
    PureShimura2.FiniteCoords.PeriodDomainPowers.boundedDenominator_holds2 G.sigma_equivariant

end PureShimuraBounds2.U.everyAtom
