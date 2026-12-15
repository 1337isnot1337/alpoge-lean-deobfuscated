/- Reading edition
P.M11927 · From a short coordinate vector to a short lattice vector

Let b be a linearly independent family of d > 0 vectors. The normalized
Gram–Schmidt vectors e form an orthonormal basis of the span
of b. Row v j records the coordinates of b j. The absolute determinant P is the
product of the unnormalized Gram–Schmidt lengths (source lines 16–27).

P.M23327 gives a nonzero y = ∑ c j • v j with |y i|ᵈ ≤ P. Use the same integers
to form x = ∑ c j • b j. Then ⟪e i, x⟫ = y i, so x is nonzero (lines 28–40).
The factor √d comes from ‖x‖² = ∑ |y i|² ≤ d (maxᵢ |y i|)². Raising the norm
bound to the dth power gives ‖x‖ᵈ ≤ (√d)ᵈ P (lines 7–14 and 41–58).

For b₀ = (0,2) and b₁ = (−2,1), the rows are (2,0) and (1,2) as in P.M23327.
Coefficients (−1,1) give y = (−1,2) and x = (−2,−1), with ‖x‖² = 5 ≤ 2 · 4.
-/

import P.NumberFields.S.ShortLatticeVectorDeterminantBound
import P.NumberFields.G.GramSchmidtCoordinateDeterminant

namespace ArithmeticCore.NumberFields
open scoped InnerProductSpace
open InnerProductSpace Submodule
private theorem norm_sq_eq_sum_gram_schmidt_inner_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) :
    ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]

theorem exists_short_lattice_vector3 : shortLatticeVectorBound := by
  intro E _ _ d b hd hb
  set e := gramSchmidtNormed ℝ b
  set v : Fin d → Fin d → ℝ := fun j i => ⟪e i, b j⟫_ℝ with hCoordinateRows
  set P := ∏ i, ‖gramSchmidt ℝ b i‖
  have hAbsDetEq : |(Matrix.of v).det| = P := abs_det_gramSchmidt_coords b
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have hDetNeZero : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hAbsDetEq
    exact hpos.ne' hAbsDetEq.symm
  have hLinearIndependent : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero hDetNeZero
  obtain ⟨y, hy, hy0, hCoordinatePowLeDet⟩ := exists_lattice_vector_pow_le_det d hd v hLinearIndependent
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  set x := ∑ j, c j • b j with hOriginalCombination
  have hInnerEqCoordinate : ∀ i, ⟪e i, x⟫_ℝ = (∑ j, c j • v j) i := by
    intro i
    simp only [hOriginalCombination, hCoordinateRows, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) := sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← hInnerEqCoordinate i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with hyDef
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [norm_sq_eq_sum_gram_schmidt_inner_sq b hb hxR, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← hInnerEqCoordinate i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← hAbsDetEq]
        exact mul_le_mul_of_nonneg_left (hCoordinatePowLeDet i₀) (by positivity)

end ArithmeticCore.NumberFields
