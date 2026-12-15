/- Reading edition
Combines analytic uniformization, Siegel action, Lie domain and estimate inputs to prove
the effective domain and chart bound statement for covers of polynomial slices.
-/

import P.Siegel.A.AnalyticInputsSecondAssembly
import P.Siegel.M.MonodromyAndSliceAssembly
import P.Siegel.C.CongruenceModulusAssembly
import P.Siegel.U.UniformHeightOrSubspaceAssembly
set_option autoImplicit false
namespace Siegel2.uniformHeightOrSubspace

theorem effective_domain_chart_bounds_of_ingredients (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (minLie : MinimalLieDomainProperties) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism)
    (defectIdeal : DerivedSubalgebraIndexBound) (u1 : AnalyticUniformization.hNeg) (hFirstCond : AnalyticUniformization.hOneLeJ) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (hUniformization : AnalyticUniformization.PolynomialComplementConnected) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec)
    (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) : EffectiveDomainAndChartBounds :=
  have h2 := haAux6 hFirstCond hSum8 hStep53 hA7
  have e1 := gram_bound_holds l1 routing_lower_bound
  have en := bound_of_coefficient_gram l1 routing_lower_bound
  have c := selectCoordinateBlock hSum8 hStep53 chain_field_results h2 e1
  have d2 := IsKeyConsistent.doubling_compatibility_assembly l1 hSum8 hStep53 IsKeyConsistent.blockDiag_package
  have f := IsKeyConsistent.diagonal_doubling_assembly hSum8 IsKeyConsistent.blockDiag_package d2 (IsKeyConsistent.bounded_rows_of_large_det_assembly hUniform12 (IsKeyConsistent.tensor_polynomial_family_compat u1 hStep53) hPowEq19)
    (IsKeyConsistent.rigidity_bucket_assembly hStep53 mon hRigidity overflow_le_bucket_capacity)
  have hCombined := joined_in_thickening path_and_homotopy_lifting avoiding_retraction_exists
  have hCubicBound := approximable_reduction_holds hSum8 hStep53 hRecursiveBound chain_field_results
    (local_section_extension hStep53 coveringMap_holds (generic_join_transfer hUniformization generic_root_count_bound local_separation_of_slices hCombined) complement_connected_dense (local_section_joins_base path_and_homotopy_lifting generic_root_count_bound))
    (cover_path_monodromy_of_ingredients hSum8 coveringMap_holds hCombined (separated_sets_step_bound straight_path_chain_bound) (assemble_height_transfer chain_field_results) (disc_chain_encoding hSum8 hStep53 continuous_lift_unique (analytic_disc_lift analyticContinuation_holds))) e1 c
    (periodStatement hSum8 hStep53 e1 (haLower2 h2 e1) wittVariables (remaining_condition h2 e1)) (monoElt hSum8 hStep53 analyticContinuation_holds continuous_lift_unique) (controlled_approx_of_same_point hSum8 hStep53 h2 e1) exists_algIndep_near
    (bounded_constant_of_reduction_inputs generic_root_count_bound IntegerRelationBound.sector_and_auxiliary_inputs FrobeniusInputs.polynomial_coeff_estimate nonvanishing_near_int_point) d2 f
  have s := heightBound_of_stabilizer G.stabilizer_centralizer_inputs_hold
  have t2 := G.complex_structure_bound_step l1 G.stabilizer_centralizer_inputs_hold
  have hGStep := G.lie_reduction_assembly l1 exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity G.stabilizer_centralizer_inputs_hold t2
  have cg := G.commutator_bound_implication hLiftCongr t2 hGStep
  have hGBase := G.pairing_mem_span_conj l1 routing_lower_bound G.stabilizer_centralizer_inputs_hold
  have hTrans := gram_reduction (scaled_adjoint_product_nonneg nonvanishing_short_word exists_torsion_mul_eval_ne_zero) integer_lattice_cramer_bounds_holds
  have e := G.smallCore_of_inputs l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif energyBounds minLie hBlock5 map_arithmeticAction2 defectIdeal
  have n := IntegerRelationBound.final_implication hSum8 locUnif hBlock5 en c hGStep (exists_const_smul_of_torsion_lifts h2 e1 c hScaledBound) (IntegerRelationBound.bound_of_inputs2 l1 en G.stabilizer_centralizer_inputs_hold IntegerRelationBound.cubic_shift_factorization_holds)
    (bound_of_perturbation_and_blocks overflow_le_bucket_capacity hBlock5 h2 e1 (G.cell_projection_bounds_of_estimates l1 exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity G.stabilizer_centralizer_inputs_hold t2)) (IntegerRelationBound.chain_bound_of_inputs l1 routing_lower_bound integer_lattice_cramer_bounds_holds G.stabilizer_centralizer_inputs_hold s hGBase)
  have m := conjugation_invariance hSum8 hStep53 routing_lower_bound map_arithmeticAction2 chain_field_results e1 c G.stabilizer_centralizer_inputs_hold
  combined_bound_implication hSum8 d2 hCubicBound (G.graded_closure_frame_assembly routing_lower_bound hBlock5 en G.stabilizer_centralizer_inputs_hold s hGStep hTrans hGBase (G.twistedCommutatorBound_holds l1 G.stabilizer_centralizer_inputs_hold s hGStep cg hGBase) e n m)
    (G.gram_frame_assembly_main routing_lower_bound hBlock5 en G.stabilizer_centralizer_inputs_hold s hGStep hTrans (G.unipotent_core_or_modulus_of_estimates l1 G.stabilizer_centralizer_inputs_hold s hGStep cg) e n m)
end Siegel2.uniformHeightOrSubspace
