/- Reading edition
Computes the kernel constants on three nodes, shows positivity of weights and determinant,
and decomposes the kernel as a weighted sum of products of explicit linear coordinate
polynomials.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.ThreeNodeKernel

theorem unitA_mul_A_pos (v : Fin 3) : 0 < complementWeight v * A v := by
  fin_cases v <;> norm_num [complementWeight, A]

theorem la_pos (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (unitA_mul_A_pos v)

theorem la_sq (v : Fin 3) : la v ^ 2 = complementWeight v * A v := Real.sq_sqrt (unitA_mul_A_pos v).le

theorem det_eq_four_div_one_hundred_twenty_five : det = 4 / 125 := by norm_num [det, kernelConst, offDiagBlock, hPowLe34]

theorem det_pos2 : 0 < det := by rw [det_eq_four_div_one_hundred_twenty_five]; norm_num

theorem sqrt_det_sq : Real.sqrt det ^ 2 = det := Real.sq_sqrt det_pos2.le

theorem det_eq_prod_A : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, det_eq_four_div_one_hundred_twenty_five]; norm_num [A]

theorem kernelContext_diag_eq {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) : bilinearKernel t t = complementWeight v * A v := by
  fin_cases v <;> simp [nodeOfIndex2] at h <;> subst h <;> norm_num [bilinearKernel, complementWeight, A, kernelConst, offDiagBlock, hPowLe34]

theorem kernelProd_eq_unit_mul : hPowLe34 = complementWeight 2 * A 2 := by norm_num [hPowLe34, complementWeight, A]

theorem parameterCoord_zero : normalizedLinearPoly 0 = C ((kernelConst + offDiagBlock * (-1)) / la 0) + C ((offDiagBlock + hPowLe34 * (-1)) / la 0) * X := by
  simp [normalizedLinearPoly, nodeOfIndex2]

theorem parameterCoord_one : normalizedLinearPoly 1 = C ((kernelConst + offDiagBlock * (-2)) / la 1) + C ((offDiagBlock + hPowLe34 * (-2)) / la 1) * X := by
  simp [normalizedLinearPoly, nodeOfIndex2]

theorem parameterCoord_two : normalizedLinearPoly 2 = C (offDiagBlock / la 2) + C (hPowLe34 / la 2) * X := by
  simp [normalizedLinearPoly, nodeOfIndex2]

theorem complementCoord_zero : orthogonalLinearPoly 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [orthogonalLinearPoly, nodeOfIndex2]

theorem complementCoord_one : orthogonalLinearPoly 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [orthogonalLinearPoly, nodeOfIndex2]

theorem complementCoord_two : orthogonalLinearPoly 2 = C (Real.sqrt det / la 2) := by
  simp [orthogonalLinearPoly, nodeOfIndex2]

theorem rescale_form_identity {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem eq_normalized_affine_product_add_sq {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem kernelContext_eq_coord_sum (v : Fin 3) (σ τ : ℝ) :
    bilinearKernel σ τ = (normalizedLinearPoly v).eval σ * (normalizedLinearPoly v).eval τ + (orthogonalLinearPoly v).eval σ * (orthogonalLinearPoly v).eval τ := by
  fin_cases v
  · show bilinearKernel σ τ = (normalizedLinearPoly 0).eval σ * (normalizedLinearPoly 0).eval τ + (orthogonalLinearPoly 0).eval σ * (orthogonalLinearPoly 0).eval τ
    rw [parameterCoord_zero, complementCoord_zero]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine rescale_form_identity (la_pos 0).ne' (la_sq 0) sqrt_det_sq ?_
    rw [det_eq_four_div_one_hundred_twenty_five]; norm_num [bilinearKernel, complementWeight, A, kernelConst, offDiagBlock, hPowLe34]; ring
  · show bilinearKernel σ τ = (normalizedLinearPoly 1).eval σ * (normalizedLinearPoly 1).eval τ + (orthogonalLinearPoly 1).eval σ * (orthogonalLinearPoly 1).eval τ
    rw [parameterCoord_one, complementCoord_one]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine rescale_form_identity (la_pos 1).ne' (la_sq 1) sqrt_det_sq ?_
    rw [det_eq_four_div_one_hundred_twenty_five]; norm_num [bilinearKernel, complementWeight, A, kernelConst, offDiagBlock, hPowLe34]; ring
  · show bilinearKernel σ τ = (normalizedLinearPoly 2).eval σ * (normalizedLinearPoly 2).eval τ + (orthogonalLinearPoly 2).eval σ * (orthogonalLinearPoly 2).eval τ
    rw [parameterCoord_two, complementCoord_two]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine eq_normalized_affine_product_add_sq (la_pos 2).ne' (la_sq 2) sqrt_det_sq ?_
    rw [det_eq_four_div_one_hundred_twenty_five]; norm_num [bilinearKernel, complementWeight, A, kernelConst, offDiagBlock, hPowLe34]; ring

theorem mul_normalized_affine_product {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem weighted_parameter_sum_eq (σ τ : ℝ) : ∑ v, complementWeight v * ((normalizedLinearPoly v).eval σ * (normalizedLinearPoly v).eval τ) = bilinearKernel σ τ := by
  rw [Fin.sum_univ_three, parameterCoord_zero, parameterCoord_one, parameterCoord_two]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [mul_normalized_affine_product (la_pos 0).ne' (la_sq 0), mul_normalized_affine_product (la_pos 1).ne' (la_sq 1),
    mul_normalized_affine_product (la_pos 2).ne' (la_sq 2)]
  norm_num [bilinearKernel, complementWeight, A, kernelConst, offDiagBlock, hPowLe34]
  ring

end ZetaTheory.Filter.ThreeNodeKernel
