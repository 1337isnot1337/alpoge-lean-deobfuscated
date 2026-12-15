/- Reading edition
Uses number field height formulas and bounds on conjugates of integral elements to
construct an annihilating integer polynomial with explicit degree and coefficient bounds.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData NumberField Polynomial Module Height

variable {F : Type} [Field F] [NumberField F]

private lemma norm_embedding_le_mulHeight3 (hS : NumberFieldOrderAndHeightFormulas) (x : F) (σ : F →+* ℂ) :
    ‖σ x‖ ≤ mulHeight₁ x := by
  have hLogLe73 : Real.log (max 1 ‖σ x‖) ≤ logHeight₁ x := by
    rw [(hS F x).2.2]
    refine le_add_of_nonneg_of_le (finsum_nonneg fun v ↦ ?_) ?_
    · exact mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
    · exact Finset.single_le_sum (f := fun τ : F →+* ℂ ↦ Real.log (max 1 ‖τ x‖))
        (fun τ _ ↦ Real.log_nonneg (le_max_left _ _)) (Finset.mem_univ σ)
  rw [logHeight₁_eq_log_mulHeight₁,
    Real.log_le_log_iff (by positivity) (mulHeight₁_pos x)] at hLogLe73
  exact (le_max_right _ _).trans hLogLe73

private lemma mul_height_le_three_pow_of_ht_le {H : ℕ} {x : F} (hx : ht x ≤ H) :
    mulHeight₁ x ≤ 3 ^ (finrank ℚ F * H) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hLogLe73 : logHeight₁ x ≤ ((finrank ℚ F * H : ℕ) : ℝ) := by
    rw [ht, div_le_iff₀ hd] at hx
    push_cast
    linarith
  calc mulHeight₁ x = Real.exp (logHeight₁ x) := (Real.exp_log (mulHeight₁_pos x)).symm
    _ ≤ Real.exp 1 ^ (finrank ℚ F * H) := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.2 hLogLe73
    _ ≤ 3 ^ (finrank ℚ F * H) := by
      gcongr
      exact Real.exp_one_lt_three.le

private lemma abs_minpoly_coeff_le {B : ℝ} (hB : 1 ≤ B) {y : F} (hy : IsIntegral ℤ y)
    (h : ∀ σ : F →+* ℂ, ‖σ y‖ ≤ B) (i : ℕ) :
    |((minpoly ℤ y).coeff i : ℝ)| ≤ B ^ finrank ℚ F * 2 ^ finrank ℚ F := by
  have hQ := Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy, coeff_map, eq_intCast,
    Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left hB] at hQ
  refine hQ.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow _ _

theorem polynomial_bound_of_height_formulas : PolynomialBoundFromHeightFormulas := by
  intro hS F _ _ H x hx
  unfold HasBoundedAnnihilatingPolynomial2 exponentialCoefficientBound
  set d := finrank ℚ F
  set M : ℝ := 3 ^ (d * H) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  obtain ⟨n, hnNonneg, hnx, hy⟩ := exists_nat_le_mulHeight₁ x
  have hxM := mul_height_le_three_pow_of_ht_le hx
  have hMBound7 : (n : ℝ) ≤ M := hnx.trans hxM
  have hσ (σ : F →+* ℂ) : ‖σ (n * x)‖ ≤ M ^ 2 := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul hMBound7 ((norm_embedding_le_mulHeight3 hS x σ).trans hxM) (norm_nonneg _)
      (by linarith)
  set Q := minpoly ℤ ((n : F) * x) with hQ
  have hMon : Q.Monic := minpoly.monic hy
  have hQAux : Q.natDegree ≤ d := by
    rw [← hMon.natDegree_map (algebraMap ℤ ℚ), hQ,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy]
    exact minpoly.natDegree_le _
  refine ⟨Q.comp (C (n : ℤ) * X), fun h ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · have h' := congr_arg (coeff · Q.natDegree) h
    simp only [comp_C_mul_X_coeff, hMon.coeff_natDegree, one_mul, coeff_zero] at h'
    exact pow_ne_zero _ (Int.natCast_ne_zero.2 hnNonneg) h'
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (hQAux.trans_lt hi), zero_mul]
  · rw [comp_C_mul_X_coeff]
    rcases le_or_gt i Q.natDegree with hi | hi
    · rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast]
      calc _ ≤ (M ^ 2) ^ d * 2 ^ d * M ^ d := by
            gcongr
            · exact abs_minpoly_coeff_le (one_le_pow₀ hM1) hy hσ i
            · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hMBound7 i).trans
                (pow_le_pow_right₀ hM1 (hi.trans hQAux))
        _ = _ := by
          have hPow27 : (27 : ℝ) ^ (d * H) = M ^ 3 := by
            rw [hM, ← pow_mul, mul_comm (d * H) 3, pow_mul (3 : ℝ) 3]
            norm_num
          rw [hPow27]
          ring
    · simp [coeff_eq_zero_of_natDegree_lt hi]
  · simp [aeval_comp, hQ, minpoly.aeval]

end ArithmeticResults.EllipticArithmetic
