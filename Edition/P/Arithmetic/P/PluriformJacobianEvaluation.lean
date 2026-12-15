/- Reading edition
Factors the dependent logarithmic Jacobian determinant as an inverse coordinate product
times a derivation matrix determinant, and applies a determinant evaluation functional to
recover a pluriform coefficient as a sum of Jacobian products.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality

open ArithmeticCore.V.SchemeSetting2

theorem dependent_jacobian_det_eq_mul_det {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    logJacobian4 D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [logJacobian4, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem coeff_eq_sum_mul_prod_jacobian_det {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : PluriForm2 k K p m →ₗ[K] K)
    (homogeneousEvaluation : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => wedgeD2 k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : power2 k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 k p (z a e) : PluriForm2 k K p m)) :
    f = ∑ a, c a * ∏ e, logJacobian4 D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [power2, map_smul, map_sum, homogeneousEvaluation, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dependent_jacobian_det_eq_mul_det, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality
