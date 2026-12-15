/- Reading edition
Passes a point on a nonsingular Weierstrass curve to an algebraic closure to combine two
auxiliary results under hypotheses on a prime.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

theorem point_result_of_algebraic_base_change : GeometricImpliesTorsionBounds := by
  classical
  intro hEval3 hValuationPower L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact hValuationPower L W p _ (normalizedTorsionProduct W p T) hΔ hp hp3 hT' (hEval3 L L _ W f p T).symm

end ArithmeticResults
