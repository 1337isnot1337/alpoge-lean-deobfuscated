/- Reading edition
Shows that admissible functions and theta coordinates composed with the chart point maps
of an analytic family are analytic at every point of the family domain.
-/

import P.PureShimura.T.ThetaCoordinateCongruenceRules
import P.PureShimura.A.ArithmeticQuotientAxiomChain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
variable {D : Datum2} {C : D.ThetaFamilyData} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : ActionDatum} (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (R : pairConsistencyIndicator D g) {j : Bool}
  {v : Point3 g} (hWitness : v ∈ g.X)
include hx hWitness

theorem analytic_comp_chart_point {f : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v hWitness).1, rfl⟩).comp_of_eq (R.hAnalytic2 j v hWitness) rfl).congr
    ((g.op.eventually_mem hWitness).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem analytic_theta_coordinate_chart (Λ : BoxOutputIndex C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (analytic_comp_chart_point hx R hWitness (Λ.holomorphic a)).fun_div ((analytic_comp_chart_point hx R hWitness ((standardProductBasis C).holomorphic c₀)).fun_pow _) (pow_ne_zero _ h0)

end PureShimura2.H.E
