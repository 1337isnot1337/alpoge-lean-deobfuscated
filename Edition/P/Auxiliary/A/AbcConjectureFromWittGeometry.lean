/- Reading edition
Derives the abc conjecture from a hypothesis through a chain of Witt geometry
implications, and then concludes it outright using a planar valuation construction whose
details lie elsewhere.
-/

module

public import P.Auxiliary.H.HardFineApproximationTheoremPart2
public import P.SpecialSubvarieties.F.FourModuleCombinedImport
public import P.Auxiliary.F.FinitePlaceHeightEstimateModelPart2
public import P.CoordinateModels.R.RationalBetweenAndBudgetInequality
public import P.CoordinateModels.C.ConstantParametersForWittConstraintBounds
public import P.CoordinateModels.I.InfiniteDepthScalingAssembly
public import P.CoordinateModels.G.GaussianFiltrationModelsExist

@[expose] public section

namespace AuxiliaryTheory

theorem abc_of_coordinate_input (h : HasGaussianFiltrationModel) : AbcWithArbitraryConstant := CoordinateModels.abc_conjecture_of_auxiliary_hypotheses CoordinateModels.exists_uniform_scale_bound CoordinateModels.heights_statement_holds (CoordinateModels.frame_spread_of_gaussian_filtration h)

theorem abc_with_arbitrary_constant : AbcWithArbitraryConstant :=
  let ⟨c⟩ := SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  abc_of_coordinate_input (PlanarValuation.transportModel c)

end AuxiliaryTheory
