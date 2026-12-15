/- Reading edition
Combines tangent comparison, relation kernels, torsion value heights, evaluation density
and equation hypotheses with a computable level function to derive the integral and Thue
corollaries.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

theorem assemble_integral_and_thue_corollaries {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : ComputableTangentComparison) (kernel : RelationGradientKernel)
    (independence : TorsionValueHeightBound) (dense : TorsionEvaluationDensity) (equations : ProjectiveChartBounds k) (construction : QuantitativeMatrixDescent) : IntegralAndThueCorollaries := by
  intro e C coneMetricMatrix
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := construction e k
  have main : UniformThetaHeightBound (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C coneMetricMatrix kernel independence dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact squareSlot.tailComplementSum.add (by fun_prop) (squareSlot.tailComplementSum.list_nat_sum (squareSlot.tailComplementSum.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have hProdEq4 : Computable fun g => N g * (m g (N g) + 1) := squareSlot.tailComplementSum.mul hN (squareSlot.tailComplementSum.add (cm.comp .id hN) (.const 1))
    have hSqTermNonneg : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, hProdEq4, ?_, main⟩
    exact squareSlot.tailComplementSum.add (squareSlot.tailComplementSum.mul (squareSlot.tailComplementSum.mul hSqTermNonneg (squareSlot.tailComplementSum.add ((hc.comp .id hProdEq4).comp .fst) (.const 1))) .snd)
      (squareSlot.tailComplementSum.list_nat_sum (squareSlot.tailComplementSum.map (squareSlot.tailComplementSum.range_bound hSqTermNonneg) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end PeriodLatticeRealization
