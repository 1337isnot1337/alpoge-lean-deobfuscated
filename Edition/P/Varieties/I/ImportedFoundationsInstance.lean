/- Reading edition
Constructs the bundle of imported foundational facts by gathering the individually proved
component results into a single structure.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.F.FinalAssemblyOfMainResults
import P.Varieties.I.IntegralOrbitIngredientsAssembly
import P.Hypersurfaces.F.FinitelyGeneratedFieldInputs
import P.AdditionalResults.U.UniformBoundsAndConditionalLangAssembly
import P.AdditionalResults.F.FiniteAutomorphismAssembly

open UniformBounds2.Top

namespace ProjectiveVarieties2.B

theorem imported_foundations : ImportedFoundations :=
  have o := to_combined_input
  have u := uniform_bound_inputs_holds
  have q := height_estimates_input
  have y := abc_reduction_laws
  have z := abc_conjecture_holds
  have l := equation_law_implications
  have w := W.integral_orbit_ingredients_hold
  have e := E.arithmetic_toolkit_holds.addClosure
  have hResolved := y.resolve z
  have hLatticeData := y.baseData3 z o.latticeInput
  have hNullAux := y.ofJacobianPower z (q.null o) (y.ofAbc z)
  have hDirectionComparison := y.assemble5 (q.comparisonData2 o) (q.directionInput o) (y.ofAbc z)
    (y.ofCombinedBound z (y.combineInputs4 z (y.firstOfAbc z) (y.secondOfAbc z))) (y.finalOfAbc z)
  have hBaseData := q.mem_range_of_mem_all_dvr o
  have hHolomorphicData := q.patchAux o u
  have hHolomorphicAux := q.holomorphicInput o u hHolomorphicData
  have hComposite := q.holomorphic o u hBaseData hHolomorphicData hHolomorphicAux
  have hRings := q.rings o
  have hProductInput := q.heightDomination o u
  have hProduct := q.product o u hProductInput
  have hRoot := q.root o u
  have hInit := q.baseData4 o
  have hStep := q.localData4 o
  have hTransfer := q.patchData o
  have hLevel := q.eq_zero_of_bounded_coefficients o
  have hCases := q.tsum_lintegral_jacobian_sq_le_mul_volume o
  have hNull := q.null o
  have hNullAux2 := q.slot_optional_label_card_le o
  have hLabelBound := q.kernelData o hNullAux2
  have hNullComb := q.jacobianData o hCases hNull hLabelBound
  have hComparisonData := q.comparisonData2 o
  have hDirectionInput := q.directionInput o
  have hDirectionData := q.directionsCover o hDirectionInput
  have hConnectionInput := q.period_representation_bounds o
  have hConnected := q.connected o
  have hBounded := q.bounded o hComparisonData hDirectionData hConnectionInput hConnected hNullAux
  have hConnectionAux := q.connectionData o hConnectionInput
  have hComparison := q.mainInput o hComparisonData hDirectionData hConnectionInput
  have hProjectiveData := q.complexifyPolynomial o
  have hProjectiveInput := q.projectiveInput o
  have hDirectionBound := q.locally_constant_of_closed_fibers o hComparisonData hDirectionInput hDirectionComparison
  have hLine := q.line o hComparisonData hDirectionData hDirectionInput hConnectionInput hDirectionComparison
  have hConnectionMap := q.indexData o hConnectionInput
  have hProjectiveAux := q.projectiveConstruction o hRings hConnectionInput hDirectionBound hLine hConnectionMap hProjectiveInput
  have hProjective := q.shiftInput o hProjectiveData hProjectiveInput hProjectiveAux
  have hUnitData := q.boundInputs o u
  have hShift := q.reductionData o
  have hFinal := q.directionsData o
  have la := w.additionLawsExistIff o e
  have hDegree := w.orderInput o e la (w.baseData5 o e la (w.degBound o e) (w.directions_computable o e)
    (w.position o e (E.height_constants_input.conductorInput o E.arithmetic_toolkit_holds)) (w.blockOfSubmodules o e))
  have hCut := w.cut o e la (w.cutInput o e)
  ⟨o, u, hComposite, hRings, hProduct, hRoot, hInit, hStep, hTransfer, hResolved, hLevel, hNullComb,
    hComparisonData, hDirectionData, hConnectionInput, hBounded, hLatticeData, hConnectionAux, hComparison, hProjective, hUnitData,
    hBaseData, hHolomorphicData, hHolomorphicAux, hShift, hFinal,
    l.hGluingAux o.sat o.gen o.cramer o.radical o.hEvaluationTransfer o.hSolutions o.solutions o.reg
      (l.hRegularityTransfer o.gen o.radical o.saturation6 o.hSolutions o.solutions o.reg), SmoothHypersurfaces2.algebraic_component_inputs.glue, SmoothHypersurfaces2.field_property_of_finite_generation, la,
    hCut, hDegree, w.order o e, w.etaInput o e la hDegree hCut (w.generator o e hTransfer (w.order o e)), theta_coordinate_derivative_relations, valuation_eq_prime_zpow, exists_weight_zero_quotient, adapted_basis_over_field_tower,
    dense_period_subspace_is_top3, descent_vanishing, generic_constancy_of_general_type, fun k K _ c _ _ _ g => UniformBounds2.AlgebraicExtensionComparison.finite_automorphisms_statement analytic_frame_coordinates2 dense_period_subspace_is_top3 twisted_tensor_addition_and_spans derivation_matrix_rigidity polynomial_reduction_properties k K c g⟩

end ProjectiveVarieties2.B
