/- Reading edition
Uses upper and positive lower bounds on Gram–Schmidt lengths to construct an integral
lower unitriangular transformation controlling both vector norms and coordinates.
-/

import P.NumberFields.L.LowerUnitriangularMatrixReduction

namespace ArithmeticCore.NumberFields
open InnerProductSpace Matrix
open scoped InnerProductSpace

private lemma lower_unitriangular_det_one {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : isLowerUnitriangular N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

theorem exists_bounded_unitriangular_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, isLowerUnitriangular U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b j‖ / g := by
  classical
  have hGsDef := gramSchmidt_def'' ℝ b
  have hGsOrtho : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 :=
    fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at hGsDef hGsOrtho hG hg'
  have hNormPos : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, hNDef⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : isLowerUnitriangular N :=
    ⟨fun i => by simp [hNDef], fun i k hik => by simp [hNDef, hik.ne', not_lt.mpr hik.le]⟩
  have hBasisExpand : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k =
        (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [hNDef, h, h.ne]
      · simp [hNDef]
      · simp [hNDef, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [hGsDef i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, hUSpec⟩ := unitriangular_reduction_bound d N hN
  obtain ⟨M, hMDef⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← hMDef] at hUSpec
  have hMDetUnit : IsUnit M.det := by
    rw [hMDef, det_mul, lower_unitriangular_det_one hN,
      lower_unitriangular_det_one (⟨fun i => by simp [hU.1 i], fun i j hij => by simp [hU.2 i j hij]⟩ :
        isLowerUnitriangular (U.map (Int.cast : ℤ → ℝ)))]
    simp
  have hUbEq : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ k, M i k • e k := by
    intro i
    simp only [hBasisExpand, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, hMDef, Matrix.mul_apply]
    simp
  refine ⟨U, hU, fun i => ?_, fun c i => ?_⟩
  · rw [hUbEq i]
    calc ‖∑ k, M i k • e k‖ ≤ ∑ k, ‖M i k • e k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (d : ℝ) ^ Nat.clog 2 d * G := by
        gcongr with k
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hUSpec i k).1 (hG k) (norm_nonneg _) (by positivity)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * G := by simp [mul_assoc]
  · simp only [hUbEq]
    obtain ⟨x, hxDef⟩ : ∃ x, x = ∑ k, c k • ∑ l, M k l • e l := ⟨_, rfl⟩
    rw [← hxDef]
    obtain ⟨t, htDef⟩ : ∃ t, t = c ᵥ* M := ⟨_, rfl⟩
    have hx : x = ∑ l, t l • e l := by
      rw [hxDef]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, htDef]
      simp [Matrix.vecMul, dotProduct]
    have ht : ∀ l, |t l| ≤ ‖x‖ / g := by
      intro l
      have hinner : ⟪e l, x⟫_ℝ = t l * ‖e l‖ ^ 2 := by
        rw [hx, inner_sum, Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        · intro m _ hml
          rw [real_inner_smul_right, hGsOrtho l m (Ne.symm hml), mul_zero]
        · simp
      have h1 := abs_real_inner_le_norm (e l) x
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖e l‖)] at h1
      have h2 : |t l| * ‖e l‖ ≤ ‖x‖ := by
        have h3 : |t l| * ‖e l‖ * ‖e l‖ ≤ ‖x‖ * ‖e l‖ := by nlinarith
        exact le_of_mul_le_mul_right h3 (hNormPos l)
      rw [le_div_iff₀ hg]
      exact (mul_le_mul_of_nonneg_left (hg' l) (abs_nonneg _)).trans h2
    have hc : c = t ᵥ* M⁻¹ := by
      rw [htDef, vecMul_vecMul, mul_nonsing_inv _ hMDetUnit, vecMul_one]
    rw [show c i = (t ᵥ* M⁻¹) i from congrFun hc i]
    calc |(t ᵥ* M⁻¹) i| ≤ ∑ l, |t l * M⁻¹ l i| := by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, ‖x‖ / g * (d : ℝ) ^ Nat.clog 2 d := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (ht l) (hUSpec l i).2 (abs_nonneg _) (div_nonneg (norm_nonneg _) hg.le)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * ‖x‖ / g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ArithmeticCore.NumberFields
