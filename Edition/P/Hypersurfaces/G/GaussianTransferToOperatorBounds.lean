/- Reading edition
Combines Gaussian moments, monomial inner products and finite-level approximation to
transfer pointwise squared polynomial inequalities to corresponding multiplication
operator bounds.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.P.PolynomialOperatorMomentBounds
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel
open Filter
theorem operator_bound_of_pointwise_bound : SmoothnessLaws → ExistsComplexFactorialMomentMeasure → MonomialVacuumInnerProd → PolynomialProjectionApproximation → PointwiseToOperatorBound := by
  intro hAddLaws hGaussNormMul hInnerMonomial cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := hGaussNormMul n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, hFin, e⟩ := fin k u
    obtain ⟨f, hfNorm, hf⟩ := PolynomialMoments.norm2 (μ := μ) (m := M.m) (m' := M.m') M.mAdjoint (fun g h => ((hAddLaws n S M).mm g h).2.1) p q v fun i j => PolynomialMoments.pair2 fun α β =>
      ⟨(hμ α β).1, by rw [hInnerMonomial n S M α β _ _ (hFin j) (hFin i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact PolynomialMoments.norm_sq_le_of_eval_norm_sq_le hfNorm hf le
  simpa using this
end SmoothHypersurfaces2.OperatorModel
