/- Reading edition
P.M37766 · From a small diagonal product to a lower bound for the form

First theorem (source lines 15–107). Let B be symmetric and positive semidefinite, with
positive diagonal and determinant, and let the product of the Bᵢᵢ be at most C det B.
Rescale it to Zᵢⱼ = Bᵢⱼ/√(BᵢᵢBⱼⱼ) (line 22). Then Z has ones on the diagonal, and det Z is
det B divided by the product of the Bᵢᵢ, so det Z ≥ 1/C (lines 50–61).

The eigenvalues of Z are nonnegative with sum g, so each is at most g + 1 (lines 67–74).
Their product is at least 1/C, and all factors but one multiply to at most (g + 1)ᵍ. Hence
no eigenvalue is below 1/(C(g + 1)ᵍ) (lines 80–97).
Substituting xᵢ = √Bᵢᵢ mᵢ in xᵀZx gives mᵀBm ≥ Σ Bᵢᵢmᵢ² / (C(g + 1)ᵍ) (lines 98–107).
If B has rows (2, 1) and (1, 2), then Z has eigenvalues 1/2 and 3/2 and determinant 3/4.

Second theorem (lines 109–140). Two unimodular matrices play different parts. U minimizes
the diagonal product (P.M76377). Sorting its columns orders the diagonal (lines 113–122),
and minimality gives 2|Bᵢⱼ| ≤ Bᵢᵢ (lines 123–124). V comes from the triangular reduction
through P.M67329 and supplies only a number. The diagonal product of U is at most that of V,
so at most C det Y with C = ((g + 1)2ᵍ)ᵍ (lines 126–129). The first theorem applies to
B = UᵀYU, since det B = det Y. The constant is 1/(C(g + 1)ᵍ), which depends only on g
(line 112).
-/

module

public import P.AdditionalResults.R.ReducedDiagonalProductBound

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

theorem weighted_diag_sum_le_quadratic_form {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (hDetPos : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have hSPos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with hDataZ
  have hZQuadForm : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, hDataZ, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (hSPos i).ne'
    have hj := (hSPos j).ne'
    field_simp
  have hZHermitian : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [hDataZ, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have hZPosSemidef : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg hZHermitian fun x => by rw [star_trivial, hZQuadForm]; exact hnn _
  have hZDiag : ∀ i, Z i i = 1 := fun i => by
    simp only [hDataZ, of_apply, hss]; exact div_self (hdiag i).ne'
  have hZEqDiagMul : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [hDataZ, of_apply, mul_diagonal, diagonal_mul]
    have hi := (hSPos i).ne'
    have hj := (hSPos j).ne'
    field_simp
  have hScaleProdEqOne : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (hSPos i).ne'
    field_simp
  have hDetZMulDiagProd : Z.det * ∏ i, Y i i = Y.det := by
    rw [hZEqDiagMul, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [hScaleProdEqOne, one_mul]
  have hDetNonneg : 0 ≤ Z.det := hZPosSemidef.det_nonneg
  have hOneLeCMulDetZ : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := hDetZMulDiagProd.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP hDetNonneg
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 hDetPos
  set μ := hZHermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hZPosSemidef.eigenvalues_nonneg i
  have hDetProd2 : Z.det = ∏ i, μ i := by
    have := hZHermitian.det_eq_prod_eigenvalues
    simpa using this
  have hSumMu : ∑ i, μ i = g := by
    have hTraceEqSumMu : Z.trace = ∑ i, μ i := by simpa using hZHermitian.trace_eq_sum_eigenvalues
    rw [← hTraceEqSumMu, trace]
    simp [hZDiag]
  have hMuLeGAddOne : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have hCPos : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have hMuLower2 : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have hProdEraseMuBound : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => hMuLeGAddOne j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hGAddOnePowPos : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos hCPos hGAddOnePowPos)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← hDetProd2]; exact hOneLeCMulDetZ
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProdEraseMuBound (hμ0 i)) hCPos.le
    linarith
  have key := quadForm_ge_of_eigenvalue_ge hZHermitian _ hMuLower2 (fun i => s i * m i)
  rw [hZQuadForm] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (hSPos i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem diagonal_comparison_of_reduction (h : ReducedDecompositionExists) : ReducedBasisExists := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨minimizer, hMinimizerAdmissible, hMinimal⟩ := exists_minimal_reduction hY
  set σ := Tuple.sort (fun i => congr minimizer Y i i) with hσ
  set U := minimizer.submatrix id σ with hUDef2
  have hU : IsUnit U.det := isUnit_det_permute_columns hMinimizerAdmissible σ
  have hUMinimal : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → diagProduct U Y ≤ diagProduct V Y := by
    intro V hV; rw [hUDef2, diagonal_product_permute_columns]; exact hMinimal V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hUDef2, congr_permute_columns, congr_permute_columns]
    exact Tuple.monotone_sort (fun i => congr minimizer Y i i) hij
  · intro i j hij
    exact twice_abs_offdiag_le_diag_of_min hY hU hUMinimal i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, hVBound⟩ := exists_diagonal_product_le_of_reduction h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [det_congr_of_isUnit hU]
      exact (hUMinimal V hV).trans hVBound
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [congr_apply_eq_dotProduct, congr_apply_eq_dotProduct, bilinear_symm_of_hermitian hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have hDetPos : 0 < (congr U Y).det := by rw [det_congr_of_isUnit hU]; exact hY.det_pos
    exact weighted_diag_sum_le_quadratic_form C hsym hnn (congr_diag_pos hY hU) hDetPos hP m

end PolynomialHeightBounds.levelReduction2
