/- Reading edition
Combines all individual reduction implications to show that the basic hypothesis bundle
yields the complete toolkit structure of valuation, generator, approximation, height and
atlas properties.
-/

import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

theorem main_of_ingredients
    (place_correspondence_holds : ValuationClassReduction) (valuation_extension_exists2 : ValuationExtensionReduction) (local_rings_facts : LocalRingsReduction) (branch_centre_exists : BranchCentreReduction) (compatible_generators_holds : GeneratorBasicsReduction)
    (generator_degree_facts : GeneratorDegreeReduction) (generator_divisor_multiplicative : MultiplicativityReduction) (frame_generator_and_divisor_lift : FrameGeneratorReduction) (vertical_generators_valid : LocalFormulaOfInputs)
    (laplacian_solvable_of_sum_zero : FlowSolvabilityStatement) (prescribed_degree_generators : PrescribedDegreeReduction) (vanishing_and_local_approximation : RightInvertibleReduction) (local_patching_exists : LocalPatchingReduction) (jet_approximation_of_degree : JetApproximationReduction)
    (projective_line_index_holds : CommonConditionReduction) (exists_section_of_positive_moment : DominatingElementReduction) (height_growth_facts : HeightGrowthReduction) (integral_generators_exist : IntegralGeneratorsReduction)
    (uniform_scaling_into_local_span : BoundedFibersStatement) (compatible_data_exists : CompatibleDataReduction) (cofinite_orthonormality : CofiniteOrthonormalReduction) (lattice_norm_of_symmetry : AffineCriticalReduction) (unit_or_inv_mem_holds : GaussComparableReduction)
    (admissible_model_for_finset : AdmissibleModelReduction) (cofinite_single_branch_model : SingleBranchModelReduction) (finite_atlas_exists : AtlasReduction) (intersection_scaling : IntersectionScalingReduction) :
    GaloisBasis → ProjectiveLineToolkit := fun k =>
  have hNestedPower : ValuationSubringClassification := place_correspondence_holds k
  have hPowerInput : ValuationExtensionExists4 := valuation_extension_exists2 k
  have hConstruction : LocalRingProperties2 := local_rings_facts k
  have hOrthogonalCore : orthogonalCore := branch_centre_exists k hNestedPower hPowerInput hConstruction
  have hConstructionAux : CompatibleGeneratorBasics := compatible_generators_holds k hConstruction
  have hCombinationInput : GeneratorDegreeFacts := generator_degree_facts k hConstruction hConstructionAux
  have hInverseInput : GeneratorMultiplicativity := generator_divisor_multiplicative k hConstruction hConstructionAux
  have hConstructionBound : FrameGeneratorAndDivisorLift := frame_generator_and_divisor_lift k hConstruction hConstructionAux
  have hSystemInput2 : LocalFormula := vertical_generators_valid k hConstruction hConstructionAux
  have hImported : WeightedFlowSolvable := laplacian_solvable_of_sum_zero
  have hSystemConsequence : PrescribedDegreeGenerators := prescribed_degree_generators k hInverseInput hSystemInput2 hImported
  have hFirstStep : IntegralPluricanonicalLifting := vanishing_and_local_approximation k hConstruction hConstructionAux hCombinationInput hInverseInput
  have hInverseConsequence : LocalPatchingExists := local_patching_exists k hConstruction hConstructionAux hFirstStep
  have hSecondStep : RiemannRochInterpolation := jet_approximation_of_degree k hConstruction hConstructionAux hCombinationInput hFirstStep
  have hThirdStep : SectionExistence := projective_line_index_holds k hConstruction hConstructionAux hSecondStep
  have hDetControlled : ExistsDominatingElement := exists_section_of_positive_moment k
  have hComparisonInput3 : HeightGrowthFacts := height_growth_facts k
  have hComparisonAux5 : IntegralGeneratorsExist := integral_generators_exist k hComparisonInput3
  have hImport : HasBoundedFibers := uniform_scaling_into_local_span
  have hAtlasInput : GaloisInvarianceProperty := compatible_data_exists k
  have hEvaluationInput : CofiniteOrthonormality := cofinite_orthonormality k
  have hFourthStep : GaloisDescentNorm := lattice_norm_of_symmetry k hEvaluationInput
  have hAtlasConstruction : GaussComparableMembership := unit_or_inv_mem_holds k hConstruction
  have hAtlasAux : AdmissibleModelForFinset := admissible_model_for_finset k hAtlasConstruction
  have hAtlasCompatibility : CofiniteSingleBranchModel := cofinite_single_branch_model k hEvaluationInput hAtlasConstruction
  have hFiniteAtlas : EtaleAtlasExists := finite_atlas_exists k hAtlasInput hAtlasAux hAtlasCompatibility
  have hComparable : MutuallyComparable := intersection_scaling k hNestedPower hDetControlled hComparisonInput3
  ⟨hNestedPower, hConstruction, hOrthogonalCore, hConstructionAux, hCombinationInput, hInverseInput, hConstructionBound, hSystemInput2, hSystemConsequence, hFirstStep, hInverseConsequence, hSecondStep,
  hThirdStep, hDetControlled, hComparisonInput3, hComparisonAux5, hImport, hAtlasInput, hEvaluationInput, hFourthStep, hAtlasConstruction, hAtlasAux, hAtlasCompatibility,
  hFiniteAtlas, hComparable⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
