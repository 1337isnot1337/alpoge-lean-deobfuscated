/- Reading edition
Shows the analytic deformation property holds over every subfield of ℂ from a supplied
hypothesis, then combines it with other inputs to derive the analytic family statement.
-/

import P.MixedShimura.A.AnalyticDeformationOfAlgebraicPoints
import P.MixedShimura.A.AlgebraicityFromMaximalIndependence

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.weightedOrderSum
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem analyticDeformation_holds (c0 : Siegel2.AnalyticUniformization.ArithmeticComputability) (K : Subfield ℂ) : HasAnalyticDeformations K := by
  intro κ _ N x j hind halg
  exact MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2.exists_analytic_deformation_of_algebraic (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2.algebraic_of_maximal_independent hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem analytic_family_statement_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement :=
  fun G L K B _ _ => analytic_family_of_deformation (analyticDeformation_holds G.c0 _) L K B

end MixedShimura2.weightedOrderSum
