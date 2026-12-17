/- Reading edition
Defines the product of a place transform matrix with a weighted power coefficient matrix
and its leading inverse blocks. It proves the product is lower triangular with unit
determinant, computes the vanishing and diagonal entries of the inverse blocks,
identifies the block action on transformed vectors, and checks compatibility with
integer casts. The namespace name `Variance` states no variance result.
-/

module
public import P.Zeta.T.ThreeNodeMatrixTriangularization
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.Variance

def transformScaleMatrix (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := placeTransformMatrix (R := ℝ) r v * weightedPowerCoeffMatrix r v

def leadingInverseBlock (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (transformScaleMatrix r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem transformScaleMatrix_blockTriangular (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (transformScaleMatrix r v) OrderDual.toDual :=
  fun _ _ hij => placeTransform_mul_upper_eq_zero r v (OrderDual.toDual_lt_toDual.1 hij)

theorem det_transformScaleMatrix_isUnit (r : ℕ) (v : Fin 3) : IsUnit (transformScaleMatrix r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (transformScaleMatrix_blockTriangular r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show transformScaleMatrix r v l l = sd r v l from placeTransform_mul_diag_eq_sd r v l]
  exact (lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)).ne'

theorem inverseBlock_eq_zero_of_lt (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (hkLtL : k < l) :
    leadingInverseBlock r v h k l = 0 := by
  have hBlockTri := transformScaleMatrix_blockTriangular r v
  haveI := (transformScaleMatrix r v).invertibleOfIsUnitDet (det_transformScaleMatrix_isUnit r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hBlockTri
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 hkLtL))

theorem inverseBlock_diag (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    leadingInverseBlock r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have hBlockTri := transformScaleMatrix_blockTriangular r v
  haveI := (transformScaleMatrix r v).invertibleOfIsUnitDet (det_transformScaleMatrix_isUnit r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hBlockTri
  set j := Fin.castLE h l
  have hmul : (transformScaleMatrix r v)⁻¹ * transformScaleMatrix r v = 1 := Matrix.nonsing_inv_mul _ (det_transformScaleMatrix_isUnit r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : transformScaleMatrix r v j j = sd r v j := placeTransform_mul_diag_eq_sd r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show transformScaleMatrix r v b j = 0 from placeTransform_mul_upper_eq_zero r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem leading_inverse_block_mul_transform_vec (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (leadingInverseBlock r v h *ᵥ fun l => transformVec v y (Fin.castLE h l)) k = ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have hBlockTri := transformScaleMatrix_blockTriangular r v
  haveI := (transformScaleMatrix r v).invertibleOfIsUnitDet (det_transformScaleMatrix_isUnit r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hBlockTri
  have hMulInv : weightedPowerCoeffMatrix r v * (weightedPowerCoeffMatrix r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_nodeMatrix r v)
  have e : transformScaleMatrix r v *ᵥ ((weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y) = transformVec v y := by
    rw [Matrix.mulVec_mulVec, transformScaleMatrix, mul_assoc, hMulInv, mul_one]
    rfl
  have e2 : (transformScaleMatrix r v)⁻¹ *ᵥ transformVec v y = (weightedPowerCoeffMatrix r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det_transformScaleMatrix_isUnit r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, leadingInverseBlock]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem applyPlaceTransform_intCast {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((transformVec v Z l : ℤ) : ℝ) = transformVec v (fun j => (Z j : ℝ)) l := by
  simp only [transformVec, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : nodeOfIndex2 v with _ | t <;> simp [placeTransformMatrix, hnd, binomialShiftMatrix]

end ZetaTheory.Filter.Variance
