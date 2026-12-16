/- Reading edition
Instantiates the monodromy step bundle with proofs of each component and derives the
Puiseux root parametrization, boundary propagation, and existence of monodromy towers from
the field arithmetic inputs.
-/

import P.GeometricBounds.M.MonodromyPackageAssembly
import P.GeometricBounds.A.AuxiliaryParameterAssemblyPart2
import P.GeometricBounds.L.LogGrowthUniquenessAndTowerAssembly
import P.GeometricBounds.L.LocalTransportAndPeriodicMonodromy
import P.GeometricBounds.P.PermutationInversionAutomorphismLifts
import P.GeometricBounds.M.MonicPolynomialRootsAndCoefficients
import P.GeometricBounds.S.SortedRootChartMonodromy
import P.GeometricBounds.M.MonodromyFixesProductsAcrossCuts
import P.GeometricBounds.M.MonodromyOfSeparatedColumnRotations
import P.GeometricBounds.P.PuiseuxParametrizationFromRootFacts
import P.GeometricBounds.A.AnalyticRootMonodromyDecomposition
import P.GeometricBounds.R.RootParametrizationAtLargeParameters
import P.GeometricBounds.C.CoveringByRootsOfSeparableFibers
import P.GeometricBounds.F.FrameFromLargeRootUniformization
import P.GeometricBounds.F.FrameTransportAcrossHorizontalSegments
import P.GeometricBounds.L.LocalBranchesAsFramePermutationCycles
import P.GeometricBounds.E.ExtendingInvariantLabelsAcrossStrips
import P.GeometricBounds.W.WeightedScalingOfPolynomialSystems
import P.GeometricBounds.C.CountingBranchesByPuncturedDiscCharts
import P.GeometricBounds.P.PrincipalCoverLiftMonodromyLaws
import P.GeometricBounds.P.PullbackOfPrincipalCoverTowers
import P.GeometricBounds.F.FrameMonodromyEdgeLabeling
import P.GeometricBounds.E.EdgeCompatibilityUnderPathTransport
import P.GeometricBounds.P.PrincipalCoverFromCompatibleEdgeLabels
import P.GeometricBounds.S.SeparatingExceptionalPointsByRotation
import P.GeometricBounds.S.SplitColumnsAndLocalBranchCounts
import P.GeometricBounds.C.ColumnProductsFromCutInvariance
import P.GeometricBounds.G.GramInterpolationEstimates
import P.GeometricBounds.S.SeparatedColumnCriterionFromFrameData
import P.GeometricBounds.F.FamilyEdgesFromSeparatedColumns
import P.GeometricBounds.C.CurveSystemMainAssembly
import P.GeometricBounds.M.MonodromyTransferForPolynomialFamilies
import P.GeometricBounds.R.RotationShiftFromCircleMonodromy
import P.GeometricBounds.N.NontrivialMonodromyAtDegeneration
import P.GeometricBounds.M.MonodromyReductionByPowerSubstitution
import P.GeometricBounds.T.TowerAssemblyAndEmptyDomainCase

namespace ArithmeticCore.MilnorWood2.RootMonodromy

theorem root_monodromy_steps : RootMonodromySteps where
  hOrderData := transport_monodromy_of_local_cover
  liftStmt := good_approx_of_pair_gadget_and_independence
  hCells := monic_polynomial_root_facts
  hCellComparison := root_chart_exists_holds
  columnExchange := monodromy_fixes_cut_products
  hCellInput := color_twist_of_column_rotations
  puiseux_root_parametrization := puiseux_of_monic_root_facts
  nested := monodromy_of_analytic_roots
  infinity := large_roots_of_monic_root_facts
  hCellsAtInfinity := fiber_root_properties_of_large_roots
  frameExists3 := nonempty_frame2
  hInfinityStep := frame_transport_laws_of_root_cover
  hInfinityComparison := frame_local_cycles_of_transport_laws
  hInfinityAux := extend_frame_invariant_labels
  systemScaling := scale_props_of_cells
  pointwise_consequence_of_curve_inputs := branch_count_of_local_parametrizations
  hLocalInput7 := principal_cover_lift_monodromy_laws
  hGlobalInput3 := tower_pullback_property
  hInfinityEstimate := edge_labeling_of_local_cycles
  hInfinityReduction := edge_compatibility_of_frame_laws
  hOrderReduction := local_map_of_edge_compatibility
  rotatedSplit := exists_rotated_split_data
  hCellReduction := column_decomposition_of_split_data
  hShearInput := column_products_fixed_of_cut_products
  estimates5 := estimates_of_covering
  separated := separated_columns_of_frame_data
  hSeparatedReduction := family_edges_of_separated_columns
  hShearEstimate2 := assemble_curve_system_main
  hLevelEstimate3 := family_monodromy_transfer
  hSeparatedEstimate := rotation_shift_of_column_twists
  hNestedEstimate := degeneration_monodromy_nontrivial
  hCombinedEstimate6 := monodromy_of_power_substitution
  hFinalEstimate4 := tower_step_of_local_monodromy

theorem puiseux_root_parametrization : puiseuxRootParametrization := root_monodromy_steps.puiseux_root_parametrization root_monodromy_steps.hCells

theorem pointwise_consequence_of_curve_inputs (additionLawsExistIff : BoxEstimates) : BranchCountFromCuspCharts :=
  root_monodromy_steps.pointwise_consequence_of_curve_inputs additionLawsExistIff (root_monodromy_steps.hCellsAtInfinity root_monodromy_steps.hCells (root_monodromy_steps.infinity root_monodromy_steps.hCells))

theorem monodromy_tower_exists (additionLawsExistIff : BoxEstimates) : MonodromyTowerExists := by
  have hOrderData : transportMonodromyProperties := root_monodromy_steps.hOrderData Order.word_order_and_analytic_steps.hOrderInput2
  have liftStmt : PermutationLiftExists := root_monodromy_steps.liftStmt Order.word_order_and_analytic_steps.hOrderBase2 Order.word_order_and_analytic_steps.hOrderStep
  have hCells : monicPolynomialRootFacts := root_monodromy_steps.hCells
  have hCellComparison : rootChartExists := root_monodromy_steps.hCellComparison liftStmt hCells
  have columnExchange : MonodromyFixesSplits := root_monodromy_steps.columnExchange
  have hCellInput : columnRotationMonodromy := root_monodromy_steps.hCellInput
  have puiseux_root_parametrization : puiseuxRootParametrization := root_monodromy_steps.puiseux_root_parametrization hCells
  have nested : circleMonodromyFactorization := root_monodromy_steps.nested hOrderData hCells columnExchange hCellInput
  have infinity : largeRootUniformization := root_monodromy_steps.infinity hCells
  have hCellsAtInfinity : RootCoveringProps := root_monodromy_steps.hCellsAtInfinity hCells infinity
  have frameExists3 : FramesExist := root_monodromy_steps.frameExists3 infinity hCellsAtInfinity
  have hInfinityStep : FrameMonodromyProps := root_monodromy_steps.hInfinityStep hCellsAtInfinity
  have hInfinityComparison : frameLocalCycleStructure := root_monodromy_steps.hInfinityComparison hCellsAtInfinity hInfinityStep
  have hInfinityAux : frameLocallyConstantExtension := root_monodromy_steps.hInfinityAux hCellsAtInfinity hInfinityStep
  have systemScaling : ScaleActionProps := root_monodromy_steps.systemScaling hCells
  have hLocalInput7 : liftMonodromyProperties := root_monodromy_steps.hLocalInput7
  have hGlobalInput3 : towerPullbackProperty := root_monodromy_steps.hGlobalInput3
  have hInfinityEstimate : edgeLabelingExists := root_monodromy_steps.hInfinityEstimate Monodromy.monodromy_package_assembled hCellsAtInfinity hInfinityStep hInfinityComparison
  have hInfinityReduction : edgeLabelingLocallyCompatible := root_monodromy_steps.hInfinityReduction Monodromy.monodromy_package_assembled hCellsAtInfinity hInfinityStep
  have hOrderReduction : localMapExists := root_monodromy_steps.hOrderReduction Monodromy.monodromy_package_assembled Order.word_order_and_analytic_steps.hOrderInput2 hInfinityReduction
  have rotatedSplit : rotatedSplitDataExists := root_monodromy_steps.rotatedSplit hCells hCellsAtInfinity systemScaling
  have hCellReduction : columnDecompositionProperty := root_monodromy_steps.hCellReduction Monodromy.monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison
  have hShearInput : columnMonodromyPreservesBlocks := root_monodromy_steps.hShearInput columnExchange
  have estimates5 : HolomorphicFrameExpansion := root_monodromy_steps.estimates5 hCellsAtInfinity
  have separated : LocalFrameComponentSeparation := root_monodromy_steps.separated
    Monodromy.monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison hInfinityAux estimates5
  have hSeparatedReduction : nondegenerateFamilyEdgeProperty := root_monodromy_steps.hSeparatedReduction Monodromy.monodromy_package_assembled hCellReduction separated
  have hShearEstimate2 : localMapTrivialNearMatched := root_monodromy_steps.hShearEstimate2
    Monodromy.monodromy_package_assembled hOrderData systemScaling hLocalInput7 hInfinityReduction rotatedSplit hCellReduction hShearInput
  have hLevelEstimate3 : localMapHomotopyInvariant := root_monodromy_steps.hLevelEstimate3 hCells hLocalInput7 (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).levels2 (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).family hShearEstimate2
  have hSeparatedEstimate : localMapRotationShift := root_monodromy_steps.hSeparatedEstimate
    hOrderData hCells columnExchange hCellInput systemScaling hLocalInput7 rotatedSplit hCellReduction hShearInput hSeparatedReduction
  have hNestedEstimate : localMapNontrivialAtDegeneration := root_monodromy_steps.hNestedEstimate
    Monodromy.monodromy_package_assembled hOrderData puiseux_root_parametrization nested systemScaling hLocalInput7 rotatedSplit hCellReduction
  have hCombinedEstimate6 : localMapPuiseuxMonodromy := root_monodromy_steps.hCombinedEstimate6
    systemScaling hLocalInput7 hShearEstimate2 hLevelEstimate3 hSeparatedEstimate hNestedEstimate
  have hFinalEstimate4 : TowerBoundsFromAdaptedLiftGrowth := root_monodromy_steps.hFinalEstimate4
    hCellComparison frameExists3 hInfinityEstimate hGlobalInput3 hOrderReduction hCombinedEstimate6
  exact conclusion_of_tower_and_monodromy hCellComparison frameExists3 hInfinityEstimate hGlobalInput3 hOrderReduction hCombinedEstimate6 hFinalEstimate4

end ArithmeticCore.MilnorWood2.RootMonodromy
