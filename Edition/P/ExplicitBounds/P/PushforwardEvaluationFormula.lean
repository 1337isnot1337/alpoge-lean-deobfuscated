/- Reading edition
Evaluates the scalar extension of the sheared ternary polynomial at a shifted
point. A private lemma computes the mapped shear as evaluation at the shifted
point over the extension field. The main theorem writes the normalized shear
value as the inverse of the value at the chart point times the polynomial at
the shifted point. There is no hypothesis that the chart value is nonzero. If
it is zero, the inverse factor is zero, so the name `normalizedShear` must not
be read as a nonzero rescaling in that case.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

private theorem map_chart_eval (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((shearHom u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [shearHom, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [shearHom]

theorem value_lift_masked_pushforward (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F)
    (x y z : L) :
    evalTernary (lift L (normalizedShear G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold evalTernary lift normalizedShear
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, map_chart_eval, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end ArithBounds.EffectiveMordell2.PlaneCurveChart
