/- Reading edition
Defines implications from local height bounds and analytic Jacobian inputs, then assembles
many theta, lattice and analytic hypotheses to prove regular models have finite real
relative heights.
-/

module
public import P.AbelianHeights.T.ThetaModelFaltingsHeightFiniteness
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

def globalBoundOfLocal : Prop := localHeightBounds → finLogNormNeBotStatement

def eventualNonnegOfLocal : Prop := localHeightBounds → finLogNormEventuallyNonnegative

def constJacobianOfAnalyticInputs : Prop :=
  regularJacobianConstAe →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → thetaCoordsSeparatePoints g M hM) →
    ThetaSeriesAnalyticity → nonIdealPolyAeNonzero → thetaRatioJacobianNonzero → kaehlerWedgeJacobian → regularModelJacobianConstant

theorem regular_model_height_finite_of_inputs (indepAux : thetaFunctionNonvanishing) (h₃ : thetaCoordinateNonvanishingReduction)
    (h₄ : valuationChartCoverReduction) (h₆ : chartLogSpanReduction) (h₇ : finiteLogCoverReduction)
    (h₈ : ∀ g, @logLatticeOfFiniteCover g) (h₉ : ∀ g, @finLogNormBoundOfLogLattice g) (hAn : ThetaSeriesAnalyticity)
    (hNull : analyticZeroSetNull) (baseInput10 : thetaRatioJacobianNonzero) (indepInput : idealZerosAreThetaPoints)
    (sumExpansion : aeRelationsAlgebraic) (hPrior : locallyAnalyticQuotient) (closureInput : regularModelJacobianConstant)
    (hIndepAux12 : aeNonzero_of_analytic) (hModelInput2 : wedgeJacobian_of_analytic) (hPointBoundsOfIndep : pointEval_of_inputs)
    (hInitialData : analyticMemChart_of_inputs) (assembleStep : chartWedge_of_analytic)
    (hUnitAux3 : wedgesUnit_of_analytic) (finish2 : regularForm_of_wedgesUnit)
    (hBase65 : localHeightBounds) (hLocalAux12 : eventualNonnegOfLocal)
    (hGlobalAux : globalBoundOfLocal) (h₁₁ : ∀ g, @finiteSupportOfFinLogNormBounds g) (hH : heightFiniteOfLocalBounds) :
    relHeightFiniteStatement :=
  rel_height_finite_of_all_inputs indepAux h₃ h₄ h₆ h₇ h₈ h₉ hAn hNull baseInput10 indepInput sumExpansion hPrior closureInput hIndepAux12
    hModelInput2 hPointBoundsOfIndep hInitialData assembleStep hUnitAux3 finish2 (hLocalAux12 hBase65) h₁₁ (hGlobalAux hBase65) hH

end ArithmeticCore.AbelianHeights2
