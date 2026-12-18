/- Reading edition
Collects quantitative algebraic and definability results and combines them to obtain
rational interior balls, valuation bounds and bounded spanning sets for complex subspaces.
-/

import P.SpecialPoints.C.ComplexFiberWitnessAssembly
import P.SpecialPoints.O.OrderEquivalenceOfLargeRealPoints
import P.SpecialPoints.A.AssemblyOfBoundedRealAlgebraicTransfer
import P.SpecialPoints.V.ValuationOrderComparisonForComplexRings
import P.SpecialPoints.S.SmallHeightAlgebraicUnitsUnderValuations
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.H.HeightTransferBetweenRealAndComplex
import P.SpecialPoints.B.BoundedRationalRelationsAmongAlgebraics
import P.SpecialPoints.B.BoundedDegreeFieldExtensionBound
import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer
import P.SpecialPoints.A.AckermannLinearSystemDegreeBound
import P.SpecialPoints.E.EffectiveIntegralClosureSpan

set_option autoImplicit false
namespace PureShimuraBounds2.K.everyAtom
theorem real_order_comparison : FieldClosureComparison.UniformPowerComparison fun x y : ℝ => x ≤ y := ⟨fun _ => le_antisymm_iff, fun _ _ _ o => mul_le_mul_iff_left₀ (by positivity)⟩
theorem algebraic_height_properties : algebraicHeightProperties := EqualityExpansion.algebraic_height_properties
theorem coordinate_height_transfer : coordinateHeightTransfer := EqualityExpansion.coordinate_height_transfer
theorem kerFixedField : boundedPrimitiveElementStatement := AuxiliaryGaloisFields.bounded_primitive_element algebraic_height_properties
theorem affineHeight2 : boundedFieldExtensionStatement := AuxiliaryGaloisFields.boundedFieldExtension_of_heightProperties algebraic_height_properties
theorem bounded_integral_kernel : boundedIntegralKernelStatement := AuxiliaryGaloisFields.bounded_integral_kernel_holds algebraic_height_properties
theorem complex_equivalence_extension : complexEquivalenceExtension := FieldClosureComparison.complex_equivalence_extension
theorem real_equivalence_extension : realEquivalenceExtension := FieldClosureComparison.equivalence_extension_of_closure (T := realOrder) (fun _ => real_order_comparison) fun _ _ => SameCoset.fieldClosureComparison_core_real_le
theorem valuation_equivalence_extension : valuationEquivalenceExtension := ValuationBound2.valuation_equivalence_extension
theorem right_base_of_compatible_forms (K : Type) [Field K] : polynomialClosureProperties K := P.right_base_of_compatible_forms K
theorem exists_int_lift_of_reduction : BoundedResidueBasisDegree := P.exists_int_lift_of_reduction
theorem complex_fiber_witnesses : complexFiberWitnesses := FieldClosureComparison.complex_fiber_witnesses
theorem real_fiber_witnesses : realFiberWitnesses := FieldClosureComparison.bounded_fiber_witnesses_of_one (T := realOrder) (fun _ => real_order_comparison) (fun _ _ => SameCoset.fieldClosureComparison_core_real_le) fun _ => FieldClosureComparison.real_le_satisfies_one
theorem upperRay : effectiveRealTailBounds := SameCoset.upperRay
theorem exists_finite_valuation_conditions : boundedRationalInteriorBall := RealAlgebraicTransfer.exists_finite_valuation_conditions real_equivalence_extension real_fiber_witnesses coordinate_height_transfer algebraic_height_properties
theorem equivariant_exponent_bounds : UniformBoundStatement := CongruenceOrbitProjectors.equivariant_exponent_bounds algebraic_height_properties
theorem uniform_valuation_exponent : ValuationDenominatorBound := CongruenceOrbitProjectors.uniform_valuation_exponent algebraic_height_properties
theorem exists_normalized_annihilator_matrix : boundedSubspaceSpanning := P.exists_normalized_annihilator_matrix complex_fiber_witnesses coordinate_height_transfer
theorem polynomial_matrix_degree_bounds : polynomialMatrixDegreeBounds := LinearSystem.polynomial_matrix_degree_bounds
theorem norm : integralFractionGeneratorBounds := IsPlaneNorm.norm
end PureShimuraBounds2.K.everyAtom
