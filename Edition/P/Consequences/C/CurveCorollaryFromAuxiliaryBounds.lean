/- Reading edition
Combines auxiliary bounds, linear system height estimates, growth closure and a lifting
hypothesis to derive a further conditional result for curves.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements

@[expose] public section

namespace ArithmeticResults.Curves2
open ArithmeticCore.V.Vojta

theorem curve_corollary_of_auxiliary_bounds : LocalAuxiliaryBoundsReduction := by
  intro hRatCase hWr hOfRatWronskian hAuxiliaryBound hIndepAux12 hModularBound hModAux2 hBase hModular hBalancedRem hSpan G G' hLift hComparison
  have hG : Good G := hLift.1
  have hIterProp : Good G^[3] := (hModular G hG).2.1 2
  have hMod := hModularBound hModular (hOfRatWronskian hRatCase hWr) hAuxiliaryBound G^[3] hIterProp (hIndepAux12 hModular G hG)
  rw [← Function.iterate_mul] at hMod
  exact hBase hModular hBalancedRem hSpan G G' hLift hComparison hMod (hModAux2 hModular hBalancedRem G hG)

end ArithmeticResults.Curves2
