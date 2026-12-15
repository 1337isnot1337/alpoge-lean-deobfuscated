/- Reading edition
Control the three linear relations and the factors introduced at each stage. Their total
degrees are at most r² + 1 and the absolute values of the coefficients are at most 3.
-/

import P.Abc.A.AuxiliaryPolynomialExports

open MvPolynomial

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore

private lemma logHeight_le_two_of_abs_le_three {x : ℤ} (hx : |x| ≤ 3) : ArithmeticCore.integerLogHeight x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold ArithmeticCore.integerLogHeight
  linarith

private lemma polyBound_of_degree_and_coeff {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : PolynomialBound k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (logHeight_le_two_of_abs_le_three (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma abs_coeff_X_le_one {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma abs_coeff_tripleForm_le_two (r : ℕ) (v : Fin 3)
    (a : PointIndex r →₀ ℕ) : |(tripleForm r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (abs_coeff_X_le_one _ a).trans (by norm_num)
  · exact (abs_coeff_X_le_one _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (PointIndex r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (PointIndex r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (PointIndex r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (PointIndex r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [abs_coeff_X_le_one (Sum.inl 0 : PointIndex r) a,
                                       abs_coeff_X_le_one (Sum.inl 1 : PointIndex r) a])

private lemma totalDegree_tripleForm_le_one (r : ℕ) (v : Fin 3) : (tripleForm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [tripleForm, totalDegree_X]
  · simp [tripleForm, totalDegree_X]
  · simp only [tripleForm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma factorProduct_eq_monomial (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (PointIndex r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (PointIndex r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma totalDegree_factorProduct_le (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (PointIndex r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (PointIndex r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem relation_and_factor_bounds : RelationAndFactorBounds := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have hOneLeK : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => polyBound_of_degree_and_coeff hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_tripleForm_le_one r v).trans hOneLeK) ?_)
    exact (totalDegree_factorProduct_le r v).trans hk
  · obtain ⟨s, hs⟩ := factorProduct_eq_monomial r v
    classical
    rw [relationPoly, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := abs_coeff_tripleForm_le_two r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact polyBound_of_degree_and_coeff hQ' (by simpa [stageFactor, totalDegree_X] using hOneLeK)
        fun a => (abs_coeff_X_le_one _ a).trans (by norm_num)
    · exact polyBound_of_degree_and_coeff hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polyBound_of_degree_and_coeff hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polyBound_of_degree_and_coeff hQ' ((totalDegree_tripleForm_le_one r _).trans hOneLeK)
        fun a => (abs_coeff_tripleForm_le_two r _ a).trans (by norm_num)

end ArithBounds.Abc.TwoStageMethod
