/- Reading edition
Combines all listed construction steps into the statement that the base hypotheses yield
existence of an intersection pairing.
-/

import P.SurfaceInequalities.I.IntersectionPairingConstructionSteps

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

theorem intersection_pairing_existence_of_inputs
    (gradedFamily_of_arithmetic : GradedFamilyStep) (integral_model_of_rings : BranchGeneratorStep) (two_generator_step : GaugeGeneratorStep) (partition_chain_step : SectionGaugeStep) (monic_estimates_step_holds : SectionGaugeAdmissibilityOfInputs)
    (orbit_index_step_holds : OrbitIndexStep) (ray_reciprocity_step_holds : RayReciprocityStep) (local_generator_construction : LocalComparisonStep) (positive_quadrant_assembly : QuantitativeBoundOfInputs) (exists_section_pair2 : AvoidHyperplanesStep)
    (canonical_general_step_holds : GenericGrowthSectionOfInputs) (fibre_interpolation_step : CoordinateBoundStep) (indep_step_holds : IndependenceOfInputs) (bound_of_finset_induction : RemovePointsStep) (sigma_zero_step : VolumeAxiomsStep)
    (exists_valuation_ring_factor : ValuationExtensionStep) (tensor_extension_step_holds : ExtensionScalingOfInputs) (serre_uniformity_step_holds : SerreUniformityStep) (tangentFrame_of_inputs : TangentFrameStep) (saturated_family_bound : EffectiveRealizationStep)
    (subfield_comparison_of_inputs : PairingSymmetryStep) (pair_generator_step : FiberDegreeStep) (improvement_step : SlopeLowerBoundStep) (uniform_bound_from_improvement : IntersectionPairingOfInputs) :
    GaloisBasis → ProjectiveLineToolkit → IntersectionPairingExistence := by
  intro k l
  have hBaseCase : StructuralData := gradedFamily_of_arithmetic k
  have hSaturation : BranchGeneratorProperties := integral_model_of_rings k l hBaseCase
  have hSaturationStep : GaugeViaBranchGenerator := two_generator_step k l hSaturation
  have hCombinedInput3 : SectionGaugeProperties := partition_chain_step k l hBaseCase hSaturation hSaturationStep
  have hDual5 : SectionGaugeAdmissibility := monic_estimates_step_holds k l hSaturation hSaturationStep hCombinedInput3
  have hRay2 : LocalCompatibility := orbit_index_step_holds k
  have hRayNormReciprocity : ModelIntersectionSymmetry := ray_reciprocity_step_holds k l hRay2
  have hReciprocityStep : LocalDivisorComparison := local_generator_construction k l hBaseCase hSaturation hSaturationStep hRayNormReciprocity
  have hStep : Quantitative2 := positive_quadrant_assembly k hBaseCase hDual5 hReciprocityStep
  have hPick : FiniteHyperplaneAvoidance := exists_section_pair2
  have hGeneralCase : GenericGrowthSectionAvoidance := canonical_general_step_holds k l hBaseCase hSaturation
  have hIndepAux : ExistsReducedAvoidingSection := fibre_interpolation_step k hBaseCase hPick hGeneralCase
  have hIndep27 : Indep := indep_step_holds k hBaseCase hCombinedInput3 hDual5 hStep hPick hGeneralCase
  have hDualInput : RemovePointsVolumeBound := bound_of_finset_induction k hBaseCase hCombinedInput3 hDual5
  have hIndepStep : QuadraticSectionGaugeBound := sigma_zero_step k hBaseCase hCombinedInput3 hDual5 hGeneralCase hIndepAux hIndep27 hDualInput
  have hTensorInput : ValuationExtensionExists3 := exists_valuation_ring_factor
  have hAux : IntersectionScalingUnderExtension := tensor_extension_step_holds k hBaseCase hTensorInput
  have hPrelim : DirectedFunctionFieldSubmodels := serre_uniformity_step_holds k
  have hExtensionStep2 : TangentFrame := tangentFrame_of_inputs hBaseCase hPick hGeneralCase hIndep27 hAux hPrelim
  have hBaseInput5 : EffectiveDivisorRealization := saturated_family_bound
  have hGeneralStep : PairingSymmetric := subfield_comparison_of_inputs hPick hGeneralCase hIndep27 hPrelim
  have hGeneralAux : PairingWithFiberDegree := pair_generator_step k l hBaseCase hPick hGeneralCase
  have hCombinedStep : PairingSlopeLowerBound := improvement_step k l hBaseCase hStep hPick hGeneralCase hTensorInput hAux hPrelim hBaseInput5 hGeneralStep hGeneralAux
  have hFinal : UniversalIntersectionPairing := uniform_bound_from_improvement k hBaseCase hDual5 hPick hGeneralCase hIndepStep hPrelim hGeneralStep hGeneralAux hCombinedStep
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using hExtensionStep2 L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), hFinal L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
