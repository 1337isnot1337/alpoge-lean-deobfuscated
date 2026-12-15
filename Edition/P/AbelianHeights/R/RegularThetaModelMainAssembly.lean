/- Reading edition
Combines theta model inputs, Galois action and normalization hypotheses to prove
proportionality of regular theta forms, height independence, and existence of regular
models with finite height.
-/

module
public import P.AbelianHeights.R.RegularModelExistenceAndHeight
public import P.AbelianHeights.R.RegularModelHeightAssembly
public import P.AbelianHeights.A.ArchimedeanSquaredNormFormula
public import P.AbelianHeights.N.NormBoundFromAreaFormula
public import P.AbelianHeights.H.HomogeneousFractionsInThetaFunctionField
public import P.AbelianHeights.L.LiftingAutomorphismsToComposita
public import P.AbelianHeights.G.GaloisDescentOfCompositumEigenvectors
public import P.AbelianHeights.C.CompositumFixedFieldByTensorProduct
public import P.AbelianHeights.H.HolomorphicAreaFormulaBound
public import P.AbelianHeights.C.ConjugationOfTopFormRelations
public import P.AbelianHeights.T.TripleFormScaling
public import P.AbelianHeights.T.TopFormModelExistenceDescent
public import P.AbelianHeights.H.HomogeneousKernelVanishing
public import P.AbelianHeights.T.ThetaRelationsGaloisConjugation
public import P.AbelianHeights.T.TransportModelAlongAutomorphism
public import P.AbelianHeights.R.RegularThetaFieldEvaluation
public import P.AbelianHeights.T.ThetaChartFiberSumBound
public import P.AbelianHeights.P.PeriodParallelotopeFiniteVolume
public import P.AbelianHeights.S.SiegelLatticeFundamentalDomain
public import P.AbelianHeights.T.ThetaProportionalityFromModelInputs
public import P.AbelianHeights.G.GenusZeroTrivialModel
public import P.AbelianHeights.H.HeightBaseChangeLocalFormulas
public import P.AbelianHeights.R.RegularDifferentialModelDescent
public import P.AbelianHeights.T.ThetaHeightFromNormFormulas
public import P.AbelianHeights.R.RegularityFromJacobianScaling
public import P.AbelianHeights.A.ArchimedeanNormJacobianFormula
public import P.AbelianHeights.T.TopFormProportionalityByDifferentials
public import P.AbelianHeights.T.ThetaTwistScalarNonvanishing
public import P.AbelianHeights.C.ConjugateThetaParametrization
public import P.AbelianHeights.T.ThetaQuasiPeriodicityUnderLattice
public import P.AbelianHeights.T.ThetaFunctionFieldEvaluationPart2
public import P.AbelianHeights.M.ModelJacobianFormScaling
public import P.AbelianHeights.P.PeriodicThetaJacobianQuotients
public import P.AbelianHeights.T.ThetaEvaluationOfScalarsAlmostEverywhere
public import P.AbelianHeights.P.PeriodicQuotientConstancy
public import P.AbelianHeights.I.ImportedTopFormProportionality
public import P.AbelianHeights.L.L2QuotientEntireness
public import P.AbelianHeights.G.GenericExtensionOfModelEvaluations
public import P.AbelianHeights.A.ArchimedeanSquaredNormScaling
public import P.AbelianHeights.T.TopFormBaseChangeCompatibility
public import P.AbelianHeights.C.ComplexPolynomialZeroSetsAreNull
public import P.AbelianHeights.N.NonvanishingThetaBaseCoordinate
public import P.AbelianHeights.T.ThetaIdealHomogeneity
public import P.AbelianHeights.R.RelativeHeightIsRealValued
public import P.AbelianHeights.D.DifferentialModelBaseChange
public import P.AbelianHeights.E.EmbeddingSumBaseChange
public import P.AbelianHeights.L.LocalLogNormBaseChangeScaling
public import P.AbelianHeights.L.LocalSumBaseChange
public import P.AbelianHeights.I.IntegralFunctionsAreConstants
public import P.AbelianHeights.C.CyclotomicEmbeddingCompatibility
public import P.AbelianHeights.C.ComplexAutomorphismExtension
public import P.AbelianHeights.C.CoprimeCharacteristicScaling
public import P.AbelianHeights.G.GaloisTwistFactorUnitNorm
public import P.AbelianHeights.T.TrivialTwistThetaIdeal

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem archSqNorm_of_constant_jacobian : archSqNormOfConstantJacobian :=
  arch_sq_norm_formula_of_chart_bounds period_parallelotope_finite_volume holomorphic_area_formula_bound
    (theta_chart_fiber_sum_bound exists_lattice_translate_fundamental theta_transform_quasi_periodic)
    exists_model_over_theta_field (generic_model_evaluation_extension volume_mv_polynomial_zeros_eq_zero)

theorem regular_jacobian_const_ae : regularJacobianConstAe :=
  jacobian_const_of_quotient l2_quotient_entire jacobian_periodic_quotient

theorem theta_height_assembly_step
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) : regularModelExists :=
  regular_model_exists_of_inputs hNF hLevelExists hIn hModelData4 theta_ideal_homogeneous
    base_coord_not_mem_ideal cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 characteristic_scaling_equiv
    twist_factor_properties const_jacobian_norm_lower_bound period_parallelotope_finite_volume
    theta_relations_conjugation conjugate_parametrization_transfer
    twist_scalar_nonzero exists_model_over_theta_field
    (archimedean_norm_bound_of_inputs period_parallelotope_finite_volume holomorphic_area_formula_bound
      exists_lattice_translate_fundamental theta_transform_quasi_periodic regular_theta_evaluation_reduction
      norm_bound_from_area_formula)
    dim_zero_model_exists

theorem theta_height_finite_assembly
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hNB : finLogNormUpperBoundAndFiniteSupport)
    (hBase9 : finLogNormNeBotStatement) : regularModelFiniteHeight :=
  regular_model_finite_height (theta_height_assembly_step hNF hLevelExists hIn hModelData4)
    (rel_height_finite_of_inputs hNB hBase9 rel_height_is_real)

theorem theta_embedding_data_all_embeddings
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) : thetaEmbeddingDataAtAllEmbeddings :=
  theta_embedding_data_of_inputs hLevelExists hIn hModelData4
    (kernel_vanishes_of_homogeneity theta_ideal_homogeneous base_coord_not_mem_ideal)
    cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 characteristic_scaling_equiv twist_factor_properties
    theta_relations_conjugation conjugate_parametrization_transfer

theorem regular_theta_forms_proportional
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hIn : thetaModelInputs) : regularThetaFormsProportional :=
  theta_proportionality_of_model_inputs (imported_top_form_assembly jacobian_scales_with_form
    regular_jacobian_const_ae) hNF hIn twist_factor_properties twisted_ideal_trivial_eq

theorem regular_theta_height_independent
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hNB : finLogNormUpperBoundAndFiniteSupport)
    (hBase9 : finLogNormNeBotStatement) (hImage18 : finLogNormSmul) : regularThetaHeightIndependent :=
  theta_height_eq_of_norm_formulas (regular_theta_forms_proportional hNF hIn) hNB hBase9 hImage18
    (archSqNorm_eq_of_jacobian (theta_embedding_data_all_embeddings hLevelExists hIn hModelData4) jacobian_scales_with_form
      eval_algebraMap_ae regular_jacobian_const_ae base_coord_not_mem_ideal
      archSqNorm_of_constant_jacobian)
    triple_form_smul formIn_eq_of_triple_eq arch_sq_norm_smul

theorem exists_regular_model_finite_height2
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hNB : finLogNormUpperBoundAndFiniteSupport)
    (hBase9 : finLogNormNeBotStatement) (hImage18 : finLogNormSmul) (hLevelFieldBound : levelStructureFieldBound)
    (hThetaModel : thetaModelOfPeriodMatrix) (hIdealOverField : ThetaIdealDefinedOverField) :
    existsRegularModelFiniteHeight :=
  exists_regular_model_height_of_inputs hLevelFieldBound hThetaModel hIdealOverField (theta_height_finite_assembly hNF hLevelExists hIn hModelData4 hNB hBase9)
    (regular_theta_height_independent hNF hLevelExists hIn hModelData4 hNB hBase9 hImage18) (regular_theta_forms_proportional hNF hIn)
    (regular_of_jacobian_scaling (theta_embedding_data_all_embeddings hLevelExists hIn hModelData4)
      jacobian_scales_with_form eval_algebraMap_ae regular_jacobian_const_ae
      base_coord_not_mem_ideal archSqNorm_of_constant_jacobian)
    (regular_model_descent_reduction differential_model_base_change
      (eigenvector_descent_of_lift_and_fixed compositum_automorphism_lift compositum_fixed_field)
      exists_transported_model triple_form_nonzero_and_proportional triple_form_relation_conjugation)
    top_form_model_existence_descent
    (height_base_change_of_local finLogNorm_base_change_scale
      local_sum_base_change sum_embeddings_baseChange)
    integral_mem_range_algebraMap

theorem regular_model_height_independent2
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hNB : finLogNormUpperBoundAndFiniteSupport)
    (hBase9 : finLogNormNeBotStatement) (hImage18 : finLogNormSmul) (hLevelFieldBound : levelStructureFieldBound)
    (hThetaModel : thetaModelOfPeriodMatrix) (hIdealOverField : ThetaIdealDefinedOverField) :
    regularModelHeightIndependent :=
  regular_model_height_indep_of_inputs hLevelFieldBound hThetaModel hIdealOverField (regular_theta_height_independent hNF hLevelExists hIn hModelData4 hNB hBase9 hImage18)
    differential_model_base_change
    (height_base_change_of_local finLogNorm_base_change_scale
      local_sum_base_change sum_embeddings_baseChange)
    integral_mem_range_algebraMap

end ArithmeticCore.AbelianHeights2
