/- Reading edition
Constructs an integral lower unitriangular multiplier that bounds every entry of the
transformed matrix and its inverse by d raised to ⌈log2 d⌉.
-/

import P.NumberFields.L.LatticeBoundsAndMultilinearInterpolation

namespace ArithmeticCore.NumberFields
open Matrix

private lemma abs_matrix_mul_entry_le2 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ} {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma det_eq_one_of_lower_unitriangular {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : isLowerUnitriangular N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma lower_unitriangular_int_cast {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (h : isLowerUnitriangular U) :
    isLowerUnitriangular (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma lower_unitriangular_one {d : ℕ} : isLowerUnitriangular (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

private lemma unitriangular_reduction_of_le_pow_two (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, isLowerUnitriangular N → ∃ U : Matrix (Fin d) (Fin d) ℤ, isLowerUnitriangular U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hdNonneg
    · exact ⟨1, lower_unitriangular_one, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, lower_unitriangular_one, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | hdNonneg
    · exact ⟨1, lower_unitriangular_one, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, hAEq⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A = N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, hBEq⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B = N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, hCEq⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C = N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : isLowerUnitriangular A := by
      subst hAEq
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : isLowerUnitriangular B := by
      subst hBEq
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hBlocks : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [hAEq]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [hCEq]
        · simp [hBEq]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, hT1Eq⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, hT2Eq⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← hT1Eq] at hT₁
    rw [← hT2Eq] at hT₂
    have hT1Unit : IsUnit T₁.det := by
      rw [hT1Eq, det_mul, det_eq_one_of_lower_unitriangular (lower_unitriangular_int_cast hU₁),
        det_eq_one_of_lower_unitriangular hA]
      simp
    have hT2Unit : IsUnit T₂.det := by
      rw [hT2Eq, det_mul, det_eq_one_of_lower_unitriangular (lower_unitriangular_int_cast hU₂),
        det_eq_one_of_lower_unitriangular hB]
      simp
    obtain ⟨Y, hYEq⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, hWEq⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) := ⟨_, rfl⟩
    obtain ⟨Z, hZEq⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have hZBound : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [hZEq, hWEq]
      rw [h']
      linarith
    obtain ⟨V, hVEq⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V = fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have hBlockEq : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [hZEq, Matrix.add_mul, hYEq, Matrix.mul_assoc (U₂.map Int.cast * C), nonsing_inv_mul _ hT1Unit,
        Matrix.mul_one, hT1Eq, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [hVEq, fromBlocks_map, hWU, fromBlocks_multiply, hBlockEq, hT1Eq, hT2Eq]
      simp
    obtain ⟨X, hXEq⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [hXEq, fromBlocks_multiply, nonsing_inv_mul _ hT1Unit, nonsing_inv_mul _ hT2Unit, Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have hOneLeSum : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hdNonneg
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have hPowLe : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans (pow_le_pow_right₀ hOneLeSum (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact hPowLe
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact hPowLe
    obtain ⟨hla, hAFirst, hAThird⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hBFirst, hBThird⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [hXEq] using (hT₁ p q).2.trans hla⟩
      · simpa [hXEq] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(abs_matrix_mul_entry_le2 hZBound (fun l j => (hT₁ l j).1) p q).trans hAThird, ?_⟩
        simp only [hXEq, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (abs_matrix_mul_entry_le2 (fun i l => (hT₂ i l).2) hZBound p q).trans hBFirst
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [hXEq] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [hVEq, hU₁.1 p]
        · simp [hVEq, hU₂.1 p]
      have hLowerTri : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [hVEq, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [hVEq]
        · have := q.isLt
          omega
        · simp [hVEq, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => hLowerTri _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, hBlocks, submatrix_mul_equiv, hT, inv_submatrix_equiv, inv_eq_left_inv hX]
      exact hbound _ _

theorem unitriangular_reduction_bound : unitriangularReductionBound := fun d N hN =>
  unitriangular_reduction_of_le_pow_two (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end ArithmeticCore.NumberFields
