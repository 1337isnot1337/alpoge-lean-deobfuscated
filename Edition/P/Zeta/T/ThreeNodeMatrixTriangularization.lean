/- Reading edition
Computes Taylor expansions of the three node coordinate polynomials, shows the shifted
coordinate matrices are triangular with diagonal at least (1/3)^r, and derives
invertibility and two-sided quadratic form comparisons.
-/

module
public import P.Zeta.T.ThreeNodeKernelDecomposition
public import P.Zeta.K.KernelPowerMatrixFactorization
public import P.Zeta.T.ThreeNodeLogDeterminant
public import P.Zeta.N.NodeTwoMatrixNormBounds
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.NodeMatrixTriangular

open ZetaTheory.Filter

theorem taylor_coeff_eq_choose_sum (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem node_shift_or_eq_two (v : Fin 3) : (∃ t : ℤ, nodeOfIndex2 v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem nat_degree_affine_le_one (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem natDegree_parameterCoord_le_one (v : Fin 3) : (normalizedLinearPoly v).natDegree ≤ 1 := by
  rcases node_shift_or_eq_two v with ⟨t, h⟩ | rfl
  · simp only [normalizedLinearPoly, h]
    exact nat_degree_affine_le_one _ _
  · rw [ThreeNodeKernel.parameterCoord_two]
    exact nat_degree_affine_le_one _ _

theorem natDegree_complementCoord_le_one (v : Fin 3) : (orthogonalLinearPoly v).natDegree ≤ 1 := by
  rcases node_shift_or_eq_two v with ⟨t, h⟩ | rfl
  · simp only [orthogonalLinearPoly, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [ThreeNodeKernel.complementCoord_two, natDegree_C]
    exact zero_le_one

theorem natDegree_mapVector_le (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (KernelFactorization.weightedPowerPoly r v l).natDegree ≤ r := by
  unfold KernelFactorization.weightedPowerPoly
  have h1 := natDegree_pow_le_of_le (r - l) (natDegree_parameterCoord_le_one v)
  have h2 := natDegree_pow_le_of_le l (natDegree_complementCoord_le_one v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (normalizedLinearPoly v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * normalizedLinearPoly v ^ (r - l))
    (q := orthogonalLinearPoly v ^ l)
  omega

theorem taylor_parameterCoord {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) :
    taylor (t : ℝ) (normalizedLinearPoly v) = C (la v) + C ((offDiagBlock + hPowLe34 * t) / la v) * X := by
  have hl := ThreeNodeKernel.la_pos v
  have hsq : la v * la v = bilinearKernel t t := by
    rw [← sq, ThreeNodeKernel.la_sq, ThreeNodeKernel.kernelContext_diag_eq h]
  have e : (kernelConst + offDiagBlock * t) / la v + (offDiagBlock + hPowLe34 * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [bilinearKernel]
    ring
  simp only [normalizedLinearPoly, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (kernelConst + offDiagBlock * (t : ℝ)) / la v
  set q := (offDiagBlock + hPowLe34 * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem taylor_complementCoord {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) :
    taylor (t : ℝ) (orthogonalLinearPoly v) = C (Real.sqrt det / la v) * X := by
  simp only [orthogonalLinearPoly, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem taylor_mapVector {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) (r l : ℕ) :
    taylor (t : ℝ) (KernelFactorization.weightedPowerPoly r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((offDiagBlock + hPowLe34 * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [KernelFactorization.weightedPowerPoly, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, taylor_parameterCoord h,
    taylor_complementCoord h]

theorem coeff_linear_pow_mul_monomial (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeff_linear_pow_top (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (nat_degree_affine_le_one x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeff_linear_pow_eq_zero_of_lt (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (nat_degree_affine_le_one x β)).trans (mul_one m).le) h)

theorem placeTransform_mul_apply_eq_taylor {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v) k l = (taylor (t : ℝ) (KernelFactorization.weightedPowerPoly r v l)).coeff k := by
  rw [taylor_coeff_eq_choose_sum _ _ r _ (natDegree_mapVector_le r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (KernelFactorization.weightedPowerPoly r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, placeTransformMatrix, h, binomialShiftMatrix, KernelFactorization.activity_eq_coeff]
  all_goals rfl

theorem placeTransform_mul_apply_two (r : ℕ) (k l : Fin (r + 1)) :
    (placeTransformMatrix (R := ℝ) r 2 * weightedPowerCoeffMatrix r 2) k l = (KernelFactorization.weightedPowerPoly r 2 l).coeff (r - k) := by
  have h2 : nodeOfIndex2 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [placeTransformMatrix, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, KernelFactorization.activity_eq_coeff, Fin.val_rev]
  congr 1
  omega

theorem mapVector_two_coeff (r l n : ℕ) :
    (KernelFactorization.weightedPowerPoly r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (offDiagBlock / la 2) + C (hPowLe34 / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [KernelFactorization.weightedPowerPoly, ThreeNodeKernel.parameterCoord_two, ThreeNodeKernel.complementCoord_two, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem kernelProd_div_la_two : hPowLe34 / la 2 = la 2 := by
  rw [div_eq_iff (ThreeNodeKernel.la_pos 2).ne', ← sq, ThreeNodeKernel.la_sq, ThreeNodeKernel.kernelProd_eq_unit_mul]

theorem one_third_le_la (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [complementWeight, A]

theorem one_third_le_sqrt_det_div_la (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := ThreeNodeKernel.la_pos v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, ThreeNodeKernel.la_sq, ThreeNodeKernel.det_eq_four_div_one_hundred_twenty_five]
  fin_cases v <;> norm_num [complementWeight, A]

theorem weighted_sq_sum_eq_quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem weighted_quadForm_sum_eq {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end ZetaTheory.Filter.NodeMatrixTriangular

namespace ZetaTheory.Filter

theorem det_eq_prod_A : det = ∏ v, A v := ThreeNodeKernel.det_eq_prod_A

theorem kernelContext_diag_eq {v : Fin 3} {t : ℤ} (h : nodeOfIndex2 v = some t) : bilinearKernel t t = complementWeight v * A v :=
  ThreeNodeKernel.kernelContext_diag_eq h

theorem kernelProd_eq_unit_mul : hPowLe34 = complementWeight 2 * A 2 := ThreeNodeKernel.kernelProd_eq_unit_mul

theorem la_sq (v : Fin 3) : la v ^ 2 = complementWeight v * A v := ThreeNodeKernel.la_sq v

theorem kernelContext_eq_coord_sum (v : Fin 3) (σ τ : ℝ) :
    bilinearKernel σ τ = (normalizedLinearPoly v).eval σ * (normalizedLinearPoly v).eval τ + (orthogonalLinearPoly v).eval σ * (orthogonalLinearPoly v).eval τ :=
  ThreeNodeKernel.kernelContext_eq_coord_sum v σ τ

theorem weighted_parameter_sum_eq (σ τ : ℝ) : ∑ v, complementWeight v * ((normalizedLinearPoly v).eval σ * (normalizedLinearPoly v).eval τ) = bilinearKernel σ τ :=
  ThreeNodeKernel.weighted_parameter_sum_eq σ τ

theorem activity_mul_transpose (r : ℕ) (v : Fin 3) : weightedPowerCoeffMatrix r v * (weightedPowerCoeffMatrix r v)ᵀ = kernelPowerMatrix r :=
  KernelFactorization.activity_mul_transpose r v

theorem weighted_gram_eq_kernelPower (r : ℕ) :
    ∑ v, complementWeight v • (weightedPowerCoeffMatrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (weightedPowerCoeffMatrix r v)ᵀ) = (r : ℝ) • kernelPowerMatrix r :=
  KernelFactorization.weighted_gram_eq_kernelPower r

theorem placeTransform_mul_upper_eq_zero (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v) k l = 0 := by
  have hKValLtL : (k : ℕ) < l := h
  have hl := l.isLt
  rcases NodeMatrixTriangular.node_shift_or_eq_two v with ⟨t, ht⟩ | rfl
  · rw [NodeMatrixTriangular.placeTransform_mul_apply_eq_taylor ht, NodeMatrixTriangular.taylor_mapVector ht, NodeMatrixTriangular.coeff_linear_pow_mul_monomial, if_neg (by omega)]
  · rw [NodeMatrixTriangular.placeTransform_mul_apply_two, NodeMatrixTriangular.mapVector_two_coeff, NodeMatrixTriangular.coeff_linear_pow_eq_zero_of_lt _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem placeTransform_mul_diag_eq_sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v) l l = sd r v l := by
  rcases NodeMatrixTriangular.node_shift_or_eq_two v with ⟨t, ht⟩ | rfl
  · rw [NodeMatrixTriangular.placeTransform_mul_apply_eq_taylor ht, NodeMatrixTriangular.taylor_mapVector ht, NodeMatrixTriangular.coeff_linear_pow_mul_monomial, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [NodeMatrixTriangular.placeTransform_mul_apply_two, NodeMatrixTriangular.mapVector_two_coeff, NodeMatrixTriangular.coeff_linear_pow_top, NodeMatrixTriangular.kernelProd_div_la_two]
    rfl

theorem third_pow_le_sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := NodeMatrixTriangular.one_third_le_la v
  have h3 := NodeMatrixTriangular.one_third_le_sqrt_det_div_la v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem isUnit_det_nodeMatrix (r : ℕ) (v : Fin 3) : IsUnit (weightedPowerCoeffMatrix r v).det := by
  have hT : (placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact placeTransform_mul_upper_eq_zero r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => placeTransform_mul_diag_eq_sd r v l
  have hProdDetNeZero : (placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)).ne'
  rw [Matrix.det_mul] at hProdDetNeZero
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hProdDetNeZero)

theorem isUnit_det_kernelPowerMatrix (r : ℕ) : IsUnit (kernelPowerMatrix r).det := by
  rw [← KernelFactorization.activity_mul_transpose r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (isUnit_det_nodeMatrix r 0).mul (isUnit_det_nodeMatrix r 0)

theorem nodeMatrix_inv_eq_transpose_mul (r : ℕ) (v : Fin 3) : (weightedPowerCoeffMatrix r v)⁻¹ = (weightedPowerCoeffMatrix r v)ᵀ * (kernelPowerMatrix r)⁻¹ := by
  have h1 : (weightedPowerCoeffMatrix r v)⁻¹ * weightedPowerCoeffMatrix r v = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_nodeMatrix r v)
  have h2 : kernelPowerMatrix r * (kernelPowerMatrix r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_kernelPowerMatrix r)
  calc (weightedPowerCoeffMatrix r v)⁻¹ = (weightedPowerCoeffMatrix r v)⁻¹ * (kernelPowerMatrix r * (kernelPowerMatrix r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((weightedPowerCoeffMatrix r v)⁻¹ * weightedPowerCoeffMatrix r v) * (weightedPowerCoeffMatrix r v)ᵀ * (kernelPowerMatrix r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (weightedPowerCoeffMatrix r v),
          KernelFactorization.activity_mul_transpose]
    _ = (weightedPowerCoeffMatrix r v)ᵀ * (kernelPowerMatrix r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem kernelPower_mulVec_inv_mulVec (r : ℕ) (y : Fin (r + 1) → ℝ) : kernelPowerMatrix r *ᵥ ((kernelPowerMatrix r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_kernelPowerMatrix r), Matrix.one_mulVec]

theorem sum_sq_inv_mulVec_eq_quadForm (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y) l ^ 2 = IsQuadraticBound r y := by
  have h := NodeMatrixTriangular.weighted_sq_sum_eq_quadForm (weightedPowerCoeffMatrix r v) (fun _ => 1) ((kernelPowerMatrix r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, KernelFactorization.activity_mul_transpose, kernelPower_mulVec_inv_mulVec,
    dotProduct_comm] at h
  rw [nodeMatrix_inv_eq_transpose_mul, ← Matrix.mulVec_mulVec, IsQuadraticBound, ← h]
  simp only [one_mul]

theorem weighted_sum_inv_mulVec_sq_eq (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y) l ^ 2 =
      r * IsQuadraticBound r y := by
  have hWeightedSqSum : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y) l ^ 2 =
      ((kernelPowerMatrix r)⁻¹ *ᵥ y) ⬝ᵥ ((weightedPowerCoeffMatrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (weightedPowerCoeffMatrix r v)ᵀ) *ᵥ ((kernelPowerMatrix r)⁻¹ *ᵥ y)) := fun v => by
    rw [nodeMatrix_inv_eq_transpose_mul, ← Matrix.mulVec_mulVec]
    exact NodeMatrixTriangular.weighted_sq_sum_eq_quadForm _ _ _
  simp only [hWeightedSqSum]
  refine (NodeMatrixTriangular.weighted_quadForm_sum_eq complementWeight (fun v => weightedPowerCoeffMatrix r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (weightedPowerCoeffMatrix r v)ᵀ)
    ((kernelPowerMatrix r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [KernelFactorization.weighted_gram_eq_kernelPower, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    kernelPower_mulVec_inv_mulVec, IsQuadraticBound, dotProduct_comm]

theorem invKernelQuadForm_equiv_sq_norm : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    IsQuadraticBound r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * IsQuadraticBound r y := by
  obtain ⟨K, hK, hb⟩ := NodeTwoMatrixBounds.nodeMatrix_two_norm_equiv
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : weightedPowerCoeffMatrix r 2 *ᵥ ((weightedPowerCoeffMatrix r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_nodeMatrix r 2), Matrix.one_mulVec]
  have hq := sum_sq_inv_mulVec_eq_quadForm r 2 y
  obtain ⟨h1, h2⟩ := hb r ((weightedPowerCoeffMatrix r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem sum_log_sd_node_indep (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  ThreeNodeLogDet.sum_log_sd_node_indep r v v'

theorem weighted_sum_log_sd_eq (r : ℕ) (v' : Fin 3) :
    ∑ v, complementWeight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (tetrahedralNumber r : ℝ) * indicatorWeight :=
  ThreeNodeLogDet.weighted_sum_log_sd_eq r v'

theorem weighted_log_ratio_eq : ∑ v, complementWeight v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = indicatorWeight :=
  ThreeNodeLogDet.weighted_log_ratio_eq

end ZetaTheory.Filter
