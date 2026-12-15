/- Reading edition
Combines roughly twenty separately stated steps, covering skeletons, Gauss points,
reductions, dimensions, parametrizations, lifts, estimates and pole degree theory, to
prove that suitable local rings exist given the ground structure.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements

namespace ArithmeticCore.ValuedFunctionFields.LocalData

theorem local_results_of_inputs2 (h1 : GluedSkeletonStep) (h2 : SkeletonSpecStep) (h3 : ImportedGaussSum) (h4 : GaussPointStep) (h5 : ReductionDifferentialStep) (hModelPointStep : DimensionStep)
    (h7 : CoordinateCoverStep) (hCommonDenominator : CommonDenominatorStep) (hUnique12 : OneCriterionOfLocalData) (hPointDescent : BoundedFactorOfInputs) (hLattice16 : LaurentParametrizationStep) (h12 : HasValueStep) (h13 : liftStep5)
    (hSplitReduction : SplitStatement) (hParam18 : ParametrizationStatement) (hValuationData2 : ParametrizedPlacesOfBoundedFactor) (hUniformBounds3 : UniformBoundsStep) (hLocalEstimate19 : LocalEstimateStep) (hGenerators7 : GeneratorPropertiesOfMarkedBranches)
    (hDerivationStep : DegreeTheoryOfInputs) (h21 : SectionFillingStep) (hFinal46 : GapChangeCriterionOfInputs) (G : GlobalGeometryInputs) : LocalModelInputs :=
  have sk := h2 G.saturated_of_lift_base (h1 G.saturated_of_lift_base)
  have hFourG := h4 G
  have hFiveG := h5 G hFourG
  have co := h7 G
  have cl := hCommonDenominator G co
  have un := hUnique12 G hFourG co cl
  have fa := hPointDescent G hFourG co cl un
  have la := hLattice16 G h3 hFourG co fa
  have va := h12 G co la
  have ge := hGenerators7 G sk co cl hFiveG.1 hFiveG.2
  have de := hDerivationStep G sk hFourG ge.1 ge.2
  ⟨sk, h3, hFiveG.2, co, fa, hSplitReduction G co la va, hParam18 G co cl fa, hUniformBounds3 G co fa va (hValuationData2 G co fa), hLocalEstimate19 G co cl fa, de,
    h21 G sk hFourG (hModelPointStep G hFourG) va (h13 G co cl fa) de, hFinal46 G.saturated_of_lift_base, ge.2, hFourG, hFiveG.1, cl, un, ge.1⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
