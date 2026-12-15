/- Reading edition
Controls the projective height of seven weighted monomials and uses the elliptic equation
to bound coordinate heights and rescaled coefficient heights.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

def weightedMonomials {K : Type*} [Field K] (a b x : K) : Fin 7 → K :=
  ![x ^ 6, x ^ 4 * a, x ^ 2 * a ^ 2, a ^ 3, x ^ 3 * b, x * a * b, b ^ 2]

private lemma log_height_div_le_log_height {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (v : ι → K) (i j : ι) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![v i, v j] = v ∘ ![i, j] := by
    ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

lemma coord_height_le_projective_add_coord {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {v : ι → K} (i : ι) {j : ι} (hj : v j ≠ 0) : logHeight₁ (v i) ≤ logHeight v + logHeight₁ (v j) := by
  have hvNeZero : v ≠ 0 := fun h => hj (by simp [h])
  have h2 : (![v j, 1] : Fin 2 → K) ≠ 0 := by
    intro h; simpa using congrFun h 1
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ hj,
    ← logHeight_fun_mul_eq hvNeZero h2]
  have h : v j • ![v i, 1] = (fun p : ι × Fin 2 => v p.1 * ![v j, 1] p.2) ∘ ![(i, 0), (j, 1)] := by
    ext k; fin_cases k <;> simp [mul_comm]
  rw [h]
  exact logHeight_comp_le _ _

lemma weighted_monomials_height_le {K : Type*} [Field K] [AdmissibleAbsValues K] {a b x : K}
    (hw : ![x ^ 6, a ^ 3, b ^ 2] ≠ 0) :
    logHeight (weightedMonomials a b x) ≤ logHeight ![x ^ 6, a ^ 3, b ^ 2] := by
  let f : Fin 7 → Fin 6 → Fin 3 := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 2, 2], ![0, 1, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]
  let S : (Fin 6 → Fin 3) → K := fun I => ∏ k, (fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) k (I k)
  have hMonomialsPow : weightedMonomials a b x ^ 6 = S ∘ f := by
    ext i; fin_cases i <;> simp [S, f, weightedMonomials, Fin.prod_univ_succ] <;> ring
  have hLogHeightPow := logHeight_pow (weightedMonomials a b x) 6
  rw [hMonomialsPow] at hLogHeightPow
  have hLogHeightSum : logHeight S = ∑ _k : Fin 6, logHeight ![x ^ 6, a ^ 3, b ^ 2] :=
    logHeight_fun_prod_eq (x := fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) fun _ => hw
  have hle := logHeight_comp_le f S
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLogHeightSum
  push_cast at hLogHeightPow hLogHeightSum
  linarith

private lemma fourth_pow_ratio_height_le {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) :
    logHeight₁ (y ^ 4 / weightedMonomials a b x j) ≤
      finrank ℚ F * Real.log 9 + 9 * logHeight (weightedMonomials a b x) := by
  have hsum : y ^ 4 = ∑ k : Fin 9, weightedMonomials a b x (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, weightedMonomials]
    ring
  rw [hsum, Finset.sum_div]
  refine (logHeight₁_sum_le _ _).trans ?_
  have hWeightEq17 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    log_height_div_le_log_height (weightedMonomials a b x) (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [hWeightEq17, Finset.card_univ, Fintype.card_fin]
  push_cast at h ⊢
  linarith

theorem weighted_mass_height_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
    y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ht x + ht y ≤ C * (1 + ht a + ht b + weightedPointHeight2 a b x) ∧
        ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + weightedPointHeight2 a b x) := by
  refine ⟨300, by norm_num, fun F _ _ a b x y hy hΔ => ?_⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hWeightEq17 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      rintro rfl
      exact hΔ (by simp [ha])
    · exact Or.inl ha
  have hw : (![x ^ 6, a ^ 3, b ^ 2] : Fin 3 → F) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    rcases hab with h | h <;> contradiction
  set H := logHeight ![x ^ 6, a ^ 3, b ^ 2] with hH
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  have hL := weighted_monomials_height_le hw
  have hHNonneg : 0 ≤ H := logHeight_nonneg _
  have ha0 := zero_le_logHeight₁ a
  have hbNonneg := zero_le_logHeight₁ b
  have hx0 := zero_le_logHeight₁ x
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogNineLe : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
  have hSixHtXLe : 6 * logHeight₁ x ≤ H + 3 * logHeight₁ a + 2 * logHeight₁ b := by
    have hLogHeightPow : logHeight₁ (x ^ 6) = 6 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (a ^ 3) = 3 * logHeight₁ a := by rw [logHeight₁_pow]; norm_num
    have h2 : logHeight₁ (b ^ 2) = 2 * logHeight₁ b := by rw [logHeight₁_pow]; norm_num
    rcases hab with ha | hb
    · have := coord_height_le_projective_add_coord (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 1) (by simpa using ha)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := coord_height_le_projective_add_coord (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 2) (by simpa using hb)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      linarith
  have hy2 : 2 * logHeight₁ y ≤ 2 * d * Real.log 2 + 4 * logHeight₁ x + logHeight₁ a + logHeight₁ b := by
    have h2 : logHeight₁ (y ^ 2) = 2 * logHeight₁ y := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have e1 := logHeight₁_add_le (x ^ 3 + a * x) b
    have e2 := logHeight₁_add_le (x ^ 3) (a * x)
    have hMulLe := logHeight₁_mul_le a x
    rw [← hy, h2, hWeightEq17] at e1
    rw [hWeightEq17, h3] at e2
    linarith
  have hHtFourthLe : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + 9 * H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / weightedMonomials a b x 1)⁻¹ := by
      simp only [weightedMonomials]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := fourth_pow_ratio_height_le hy 1
    linarith
  have hHtSixthLe : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + 9 * H) := by
    have e : ((x / y) ^ 6 * b) ^ 2 = ((y ^ 4 / weightedMonomials a b x 0) * (y ^ 4 / weightedMonomials a b x 0) *
        (y ^ 4 / weightedMonomials a b x 6))⁻¹ := by
      simp only [weightedMonomials]
      simp
      field_simp
    have h2 : logHeight₁ (((x / y) ^ 6 * b) ^ 2) = 2 * logHeight₁ ((x / y) ^ 6 * b) := by
      rw [logHeight₁_pow]; norm_num
    rw [← h2, e, logHeight₁_inv]
    have m1 := logHeight₁_mul_le ((y ^ 4 / weightedMonomials a b x 0) * (y ^ 4 / weightedMonomials a b x 0))
      (y ^ 4 / weightedMonomials a b x 6)
    have hMulSelfLe := logHeight₁_mul_le (y ^ 4 / weightedMonomials a b x 0) (y ^ 4 / weightedMonomials a b x 0)
    have hRatioZero := fourth_pow_ratio_height_le hy 0
    have hRatioSix := fourth_pow_ratio_height_le hy 6
    linarith
  have hy0 := zero_le_logHeight₁ y
  have hW : weightedPointHeight2 a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (300 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      300 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    nlinarith
  · rw [← add_div, show (300 : ℝ) * (1 + H / (12 * d)) = 300 * (d + H / 12) / d by field_simp]
    gcongr
    nlinarith

end ArithmeticResults.Integral
