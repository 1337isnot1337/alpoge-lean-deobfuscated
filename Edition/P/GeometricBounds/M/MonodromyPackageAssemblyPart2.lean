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

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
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

theorem puiseux_root_parametrization : puiseuxRootParametrization := slope_one_ingredients.puiseux_root_parametrization slope_one_ingredients.hCells

theorem pointwise_consequence_of_curve_inputs (additionLawsExistIff : BoxEstimates) : BranchCountFromCuspCharts :=
  slope_one_ingredients.pointwise_consequence_of_curve_inputs additionLawsExistIff (slope_one_ingredients.hCellsAtInfinity slope_one_ingredients.hCells (slope_one_ingredients.infinity slope_one_ingredients.hCells))

theorem monodromy_tower_exists (additionLawsExistIff : BoxEstimates) : MonodromyTowerExists := by
  have hOrderData : transportMonodromyProperties := slope_one_ingredients.hOrderData Order.slope_one_ingredients.hOrderInput2
  have liftStmt : PermutationLiftExists := slope_one_ingredients.liftStmt Order.slope_one_ingredients.hOrderBase2 Order.slope_one_ingredients.hOrderStep
  have hCells : monicPolynomialRootFacts := slope_one_ingredients.hCells
  have hCellComparison : rootChartExists := slope_one_ingredients.hCellComparison liftStmt hCells
  have columnExchange : MonodromyFixesSplits := slope_one_ingredients.columnExchange
  have hCellInput : columnRotationMonodromy := slope_one_ingredients.hCellInput
  have puiseux_root_parametrization : puiseuxRootParametrization := slope_one_ingredients.puiseux_root_parametrization hCells
  have nested : circleMonodromyFactorization := slope_one_ingredients.nested hOrderData hCells columnExchange hCellInput
  have infinity : largeRootUniformization := slope_one_ingredients.infinity hCells
  have hCellsAtInfinity : RootCoveringProps := slope_one_ingredients.hCellsAtInfinity hCells infinity
  have frameExists3 : FramesExist := slope_one_ingredients.frameExists3 infinity hCellsAtInfinity
  have hInfinityStep : FrameMonodromyProps := slope_one_ingredients.hInfinityStep hCellsAtInfinity
  have hInfinityComparison : frameLocalCycleStructure := slope_one_ingredients.hInfinityComparison hCellsAtInfinity hInfinityStep
  have hInfinityAux : frameLocallyConstantExtension := slope_one_ingredients.hInfinityAux hCellsAtInfinity hInfinityStep
  have systemScaling : ScaleActionProps := slope_one_ingredients.systemScaling hCells
  have hLocalInput7 : liftMonodromyProperties := slope_one_ingredients.hLocalInput7
  have hGlobalInput3 : towerPullbackProperty := slope_one_ingredients.hGlobalInput3
  have hInfinityEstimate : edgeLabelingExists := slope_one_ingredients.hInfinityEstimate Monodromy.monodromy_package_assembled hCellsAtInfinity hInfinityStep hInfinityComparison
  have hInfinityReduction : edgeLabelingLocallyCompatible := slope_one_ingredients.hInfinityReduction Monodromy.monodromy_package_assembled hCellsAtInfinity hInfinityStep
  have hOrderReduction : localMapExists := slope_one_ingredients.hOrderReduction Monodromy.monodromy_package_assembled Order.slope_one_ingredients.hOrderInput2 hInfinityReduction
  have rotatedSplit : rotatedSplitDataExists := slope_one_ingredients.rotatedSplit hCells hCellsAtInfinity systemScaling
  have hCellReduction : columnDecompositionProperty := slope_one_ingredients.hCellReduction Monodromy.monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison
  have hShearInput : columnMonodromyPreservesBlocks := slope_one_ingredients.hShearInput columnExchange
  have estimates5 : HolomorphicFrameExpansion := slope_one_ingredients.estimates5 hCellsAtInfinity
  have separated : LocalFrameComponentSeparation := slope_one_ingredients.separated
    Monodromy.monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison hInfinityAux estimates5
  have hSeparatedReduction : nondegenerateFamilyEdgeProperty := slope_one_ingredients.hSeparatedReduction Monodromy.monodromy_package_assembled hCellReduction separated
  have hShearEstimate2 : localMapTrivialNearMatched := slope_one_ingredients.hShearEstimate2
    Monodromy.monodromy_package_assembled hOrderData systemScaling hLocalInput7 hInfinityReduction rotatedSplit hCellReduction hShearInput
  have hLevelEstimate3 : localMapHomotopyInvariant := slope_one_ingredients.hLevelEstimate3 hCells hLocalInput7 (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).levels2 (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).family hShearEstimate2
  have hSeparatedEstimate : localMapRotationShift := slope_one_ingredients.hSeparatedEstimate
    hOrderData hCells columnExchange hCellInput systemScaling hLocalInput7 rotatedSplit hCellReduction hShearInput hSeparatedReduction
  have hNestedEstimate : localMapNontrivialAtDegeneration := slope_one_ingredients.hNestedEstimate
    Monodromy.monodromy_package_assembled hOrderData puiseux_root_parametrization nested systemScaling hLocalInput7 rotatedSplit hCellReduction
  have hCombinedEstimate6 : localMapPuiseuxMonodromy := slope_one_ingredients.hCombinedEstimate6
    systemScaling hLocalInput7 hShearEstimate2 hLevelEstimate3 hSeparatedEstimate hNestedEstimate
  have hFinalEstimate4 : TowerBoundsFromAdaptedLiftGrowth := slope_one_ingredients.hFinalEstimate4
    hCellComparison frameExists3 hInfinityEstimate hGlobalInput3 hOrderReduction hCombinedEstimate6
  exact conclusion_of_tower_and_monodromy hCellComparison frameExists3 hInfinityEstimate hGlobalInput3 hOrderReduction hCombinedEstimate6 hFinalEstimate4

end ArithmeticCore.MilnorWood2.RootMonodromy
