/- Reading edition
Combines the many component existence results and step implications into the final
statements that uniform frames exist under the standing hypotheses.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem uniform_frame_existence_of_inputs (k : GaloisBasis) (it : IntersectionPairingExistence) (h1 : ExtensionExistenceWithKernelInclusion) (h2 : ExtensionDerivationsOnAlgebraicClosure) (h3 : GrowthApproximationInFirstMoment) (h4 : UniformGrowthWitnessExistence) (h5 : MatrixHeightUniformity)
    (exposedVanishing : DualBoundOfLocalShift) (h7 : MatrixDropDeterminantBounds) (dropBound : dropReduction) (packageCount : PointedCurveExistence) (basisInvariance : LogarithmicDataOfExtension) (shiftCorrespondence : GeneratorTransferWithFiberShift) (h12 : isNontrivialCluster) (h13 : SelfIntersectionBoundOfNonnegFlagDegrees)
    (hPairingFacts : canonicalPairingFacts) (hCopyBound2 : copyBoundBySelfPairing) (hSectionClasses : sectionDivisorClasses) : DifferentialFormCriterion := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have hMean := k.degreeSub.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * genus2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus2 Ω F - 2 with hChiDeriv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, hYSpec, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := hMean.slot_optional_label_card_le N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.saturated_of_lift_base.liftExt L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have hEst := exposedVanishing L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.hPreserved3
    exact ⟨c, fun v hWitness => hc v ((hball b v).1 hWitness)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', hPi, hst, hChiIneq⟩ :=
    dropBound L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ hEst (by positivity)
  have s1 : IsAdmissiblePlaceFunction ((1 / 3 : ℝ) • y) := hMean.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : IsAdmissiblePlaceFunction ((-χ / 3) • matrixNormDrop ν E.Ξ) := hMean.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : IsAdmissiblePlaceFunction ((1 / 3 : ℝ) • y + (-χ / 3) • matrixNormDrop ν E.Ξ) := hMean.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : mean2 ((1 / 3 : ℝ) • y + (-χ / 3) • matrixNormDrop ν E.Ξ) = 1 / 3 * mean2 y + -χ / 3 * mean2 (matrixNormDrop ν E.Ξ) := by
    rw [hMean.linear2.add _ _ s1 s2, hMean.linear2.smul _ _ hy, hMean.linear2.smul _ _ hls]
  obtain ⟨m1, hRhoInvMul, hCanonHeight⟩ := packageCount L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, hTwoPowLe, hFourSmulMem⟩ => by
    have := hl b m m' (fun v hWitness => p1 v ((hball b v).1 hWitness)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) hTwoPowLe
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨baseWitness, G, hS⟩ := basisInvariance L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((hSectionClasses L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := shiftCorrespondence L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' hPi
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz baseWitness m1 hRhoInvMul hCanonHeight
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := hPairingFacts L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have hIdentity := hCopyBound2 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have hScaled := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at hScaled
  have hChiScaledIneq := mul_le_mul_of_nonneg_right hChiIneq hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at hChiScaledIneq
  linarith

theorem uniform_frame_existence_of_auxiliary_bounds
    (matrix_height_uniformity_holds : CoordLatticeNormStep) (log_summable_proof : LogSummableStep) (transfer_cost_proof : MatrixDropBoundsOfBase) (degree_bound_proof : DegreeBoundStep) (basis_approx_step_holds : BasisApproxStep)
    (successive_minima_split_proof : MinimaSplitStep) (base_change_step_holds : LocalDataApproximationReduction) (isometric_transfer_holds : QuotientReductionStep) (general_case_step_proof : GeneralCaseStep)
    (generic_point_base_change_proof : GenericPointBaseChangeStep) (height_pairing_proof : HeightPairingStep) (lattice_estimate_nef_holds : PositivityStep) (differential_dependence_proof : DifferentialSpanningStatement)
    (valuation_descent_step_holds : ValuationDescentStep) (span_obstruction_step_holds : SpanObstructionStep) (generic_drop_step_holds : ShiftedDivisorStep) (uniform_box_step_proof : UniformBoxStep) (tagged_basis_proof : TaggedBasisStep)
    (split_gadget_estimate_holds : SlotValuationStep) (pairing_identity_step_proof : PairingIdentityStep) (no_concentration_proof : SelfIntersectionBoundOfInputs) (local_point_data_proof : SectionFamilyReduction) (directional_rigidity_holds2 : MainImplication2)
    (section_supremum_step_proof : DerivationDivisorStep) (preliminaries_holds : BranchPlaceFormulaOfInputs) (adapted_basis_step_proof : AdaptedBasisStep) (bounded_evaluation_representation_of_inputs : BoundedEvaluationRepresentationOfInputs)
    (frames_step_proof : FramesStep) (shifted_derivation_holds : SetupStep) (swapped_generator_step_proof : DirectionalBoundStep) (span_holds : SpanOfSetupAndInputs) (branch_ideal_proof : SignedParameterBoundsOfInputs)
    (local_drop_bound_proof : ChartSolutionStep) (expression_bound_existence_holds : ExpressionBoundStep) (admissible_extension_holds : AdmissibleExtensionStep) (vanishing_weights_holds : VanishingWeightsStep)
    (pencil_quotient_step_proof : PencilSpanStep) (appended_basis_step_proof : UniformDropStep) (plane_points_in_box_proof : AuxiliaryConclusionReduction) (square_root_valuation_proof : CountStep)
    (basis_change_invariance_holds : BasisChangeStep) (shift_compatible_holds : ShiftCompatibleStep) (finite_place_step_proof : extensionExistenceReduction) (alg_closure_ratfunc_proof : ExtensionDerivationsOfBase)
    (derivation_invariance_proof : compatibleActionReduction) (modular_action_invariance_proof : labelSymmetryReduction) (automorphism_invariance_holds : countSymmetryReduction) (monotonicity_proof : monotoneSubadditiveReduction)
    (scaling_invariance_proof : InfiniteDepthScalingOfInputs) (large_defect_reduction2 : BoundednessReduction) (cofinite_generic_behavior_proof : cofiniteBehaviorReduction) (plain_facts_proof : CofiniteExtensionDataOfInputs) (main_height_statement_holds : MainHeightStatementOfBase)
    (cubic_section_existence_holds : freeSplitReduction) (final_reduction_proof : GrowthApproximationOfInputs) (bounded_families_assembly_proof : globalModelReduction) (nullstellensatz_witness_proof : nullstellensatzWitnessStatement) (section_divisor_reduction_proof : sectionDivisorReduction)
    (families_step_proof : PointedCurveExistenceOfInputs) (degree_balance_holds : degreeBalanceReduction) (pairing_bound_reduction_proof : pairingBoundReduction) (degree_bound_holds2 : canonicalPairingReduction) (quadratic_growth_proof : copyBoundReduction)
    (logarithmic_data_of_extension_inputs : LogarithmicDataOfExtensionInputs) (nontrivial_cluster_reduction_proof : nontrivialClusterReduction) :
    GaloisBasis → ProjectiveLineToolkit → hasBasicBound.logDifferentialDependence → IntersectionPairingExistence → LeadingDivisorExistence → LeadingDivisorQuadraticBound → DifferentialFormCriterion := by
  intro k hSetup hPrep it hItSpec hQuadBound
  have hInitialBound7 : MatrixHeightUniformity := matrix_height_uniformity_holds k
  have hLogSummable : DualBoundOfLocalShift := log_summable_proof k
  have hLocalEstimate14 : MatrixDropDeterminantBounds := transfer_cost_proof k
  have hLocalConsequence : QuotientDegreeLeDropMoment := degree_bound_proof k hLocalEstimate14
  have hGlobalEstimate : BasisNearDegreeBound := basis_approx_step_holds k
  have hAuxEstimate13 : SuccessiveMinimaSplit := successive_minima_split_proof k
  have hReducedEstimate2 : LocalDataApproximation := base_change_step_holds k hSetup hAuxEstimate13
  have hCombinedBound4 : dropReduction := isometric_transfer_holds k hLocalConsequence hGlobalEstimate hReducedEstimate2
  have hIgnoreEstimate : ExistsGeneralCaseBasis := general_case_step_proof k hSetup
  have hBase30 : LocalDivisorGeneratorLaws := generic_point_base_change_proof
  have hCover25 : HeightPairingLowerBound := height_pairing_proof k hSetup hBase30
  have hSeparation4 : LatticeNefBounds := lattice_estimate_nef_holds k hSetup hBase30
  have hCost : DifferentialsSpanOfAlgebraicExtension := differential_dependence_proof
  have hCostBound4 : ValuationExtensionSpanDescent := valuation_descent_step_holds
  have hCostEstimate : LogDerivativeSpanObstruction := span_obstruction_step_holds hPrep hCost hCostBound4
  have hLattice4 : GeneratorTransferWithFiberShift := generic_drop_step_holds k hSetup hBase30
  have hFamily19 : UniformBoxBoundStatement := uniform_box_step_proof k hSetup hBase30 hCostEstimate
  have hDensityInput : TaggedSpanAndBasis := tagged_basis_proof k hSetup hBase30
  have hTransversal : TriangularGadgetBounds := split_gadget_estimate_holds k hSetup hBase30
  have hLines : IntersectionSumLowerBound := pairing_identity_step_proof k hSetup hBase30 hAuxEstimate13 hCover25 hSeparation4 hTransversal
  have hLayeredFamily : SelfIntersectionBoundOfNonnegFlagDegrees := no_concentration_proof k hSetup hBase30 hItSpec hQuadBound hAuxEstimate13 hIgnoreEstimate hFamily19 hDensityInput hLines
  have hLocalData11 : SectionFamilyProperties := local_point_data_proof k hSetup
  have hLocalBound22 : DirectionalRigidity := directional_rigidity_holds2 k hSetup hLocalData11
  have hPrelimInput : DerivationDivisorBalance := section_supremum_step_proof k hSetup
  have hPrelim3 : BranchPlaceResidueFormula := preliminaries_holds k hSetup
  have hPrelimConsequence : AdaptedBasisExistence := adapted_basis_step_proof k hSetup hPrelim3
  have hPointBounds3 : BoundedEvaluationRepresentation := bounded_evaluation_representation_of_inputs k hSetup
  have hPointEstimate3 : FramesExistence := frames_step_proof k hSetup hPrelim3 hPointBounds3
  have hSetup11 : DerivationCompatibility := shifted_derivation_holds k hSetup
  have hSetupBound : DirectionalBoundExistence := swapped_generator_step_proof k hSetup hLocalBound22 hSetup11
  have hSpan21 : Span := span_holds k hSetup hSetup11
  have hAuxSpace : SignedParameterGeneratorBounds := branch_ideal_proof k hSetup
  have hAuxBound16 : ChartSolutionExistence := local_drop_bound_proof k hSetup
  have hLocalEstimate15 : ExpressionBoundExistence := expression_bound_existence_holds k hSetup hLocalData11 hSpan21 hAuxSpace hAuxBound16
  have hPrelimHeight : AdmissibleExtensionBuild := admissible_extension_holds k hSetup hPrelimInput
  have hPrelimDegree : VanishingWeightsAtExposed := vanishing_weights_holds k hSetup hPrelimInput
  have hInitial15 : PencilSpanProperty := pencil_quotient_step_proof k hSetup
  have hGround : UniformDropBound := appended_basis_step_proof k
  have hGroundInput : OrderSumBound := plane_points_in_box_proof k hSetup
  have hGroundEstimate : CountExistence := square_root_valuation_proof k hSetup hPrelimInput hGroundInput
  have hStructure6 : BasisChangeInvariance := basis_change_invariance_holds k
  have hShiftCorr : GrowthFunctionChangeOfBasis := shift_compatible_holds k
  have hFinitePlace : ExtensionExistenceWithKernelInclusion := finite_place_step_proof k hSetup
  have hPlaces2 : ExtensionDerivationsOnAlgebraicClosure := alg_closure_ratfunc_proof k
  have hTransfer29 : compatibleActionExists := derivation_invariance_proof k
  have hDescent3 : labelSymmetryTransport := modular_action_invariance_proof k
  have hEntropy3 : countSymmetryTransport := automorphism_invariance_holds k
  have hMonotoneSubadd : GrowthFunctionBoundedEnlargement := monotonicity_proof k
  have hDepthScaling : InfiniteDepthScaling := scaling_invariance_proof k
  have hMainHeight : FiniteWitnessCondition := main_height_statement_holds k
  have hHeightInput6 : freeSplitConfigExists := cubic_section_existence_holds k hSetup
  have hAuxFact : GenericLinearCombinationPrinciple := nullstellensatz_witness_proof
  have hDegree11 : sectionDivisorClasses := section_divisor_reduction_proof k
  have hDegreeBalance : PlaceHeightMomentMinorant := degree_balance_holds k hSetup hDegree11
  have hBalanceBound : pairingFirstMomentBound := pairing_bound_reduction_proof k hAuxFact hDegree11 hDegreeBalance
  have hDegreeBound19 : canonicalPairingFacts := degree_bound_holds2 k hSetup hDegree11
  have hDegreeEstimate4 : copyBoundBySelfPairing := quadratic_growth_proof k hSetup hPrelimInput hHeightInput6 hDegree11 hDegreeBound19
  have hCombined13 : isNontrivialCluster := nontrivial_cluster_reduction_proof k hPlaces2 hDegree11 hBalanceBound hDegreeBound19 hDegreeEstimate4
  have hZeroInput : GrowthFunctionExistenceOfLocalData := zero_of_forall hPrelimConsequence hPointEstimate3 hSetupBound hLocalEstimate15 hPrelimHeight hPrelimDegree
    hInitial15 hGround hGroundEstimate hStructure6 hShiftCorr
  have hBounded11 : Bounded2 := large_defect_reduction2 k hSetup hDegree11
  have hBasisInput : cofiniteGenericBehavior := cofinite_generic_behavior_proof k hSetup hDegree11
  have hBasis9 : CofiniteExtensionDataOfOnePoint := plain_facts_proof k hSetup hDegree11 hBasisInput
  have hUniform9 : GrowthApproximationInFirstMoment := final_reduction_proof k hLocalData11 hZeroInput hTransfer29 hDescent3 hEntropy3 hHeightInput6
  have hFinal18 : UniformGrowthWitnessExistence := bounded_families_assembly_proof k hTransfer29 hDescent3 hEntropy3 hMonotoneSubadd hDepthScaling hBounded11 hBasisInput hBasis9 hMainHeight
  have hPointedCurve : PointedCurveExistence := families_step_proof k hTransfer29 hEntropy3 hBasisInput hAuxFact hDegree11
  have hTensorExt : LogarithmicDataOfExtension := logarithmic_data_of_extension_inputs k hSetup hBase30 hDegree11 hBasisInput
  exact uniform_frame_existence_of_inputs k it hFinitePlace hPlaces2 hUniform9 hFinal18 hInitialBound7 hLogSummable hLocalEstimate14 hCombinedBound4 hPointedCurve hTensorExt hLattice4 hCombined13
    hLayeredFamily hDegreeBound19 hDegreeEstimate4 hDegree11

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
