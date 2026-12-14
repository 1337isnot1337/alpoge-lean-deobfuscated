import P.M46214

/-!
# Degree and coefficient height bounds for the factorization polynomials

Each relation subtracts a monomial from a linear form. Bounding coefficients
by three keeps their logarithmic height at most two. The sum of the
exponents of the monomial fits within the chosen total degree budget.
-/

open MvPolynomial
open w439130

namespace RationalAbcReading.Original

open w439130 renaming
  v023688 → integerLogHeight,
  v665907 → PolynomialBound
open w439130.w564828 renaming
  w937576 → VariableIndex,
  v489398 → linearForm,
  v748800 → relationPoly,
  v485645 → stageFactor,
  w881079 → PolynomialBounds

-- Project 11 · P.M94397 · lines 8–103
private lemma logHeight_le_two_of_abs_le_three {x : ℤ} (hx : |x| ≤ 3) : integerLogHeight x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold integerLogHeight
  linarith

-- Reduce the height constraint to an absolute bound on each coefficient.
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

private lemma abs_coeff_linearForm_le_two (r : ℕ) (v : Fin 3)
    (a : VariableIndex r →₀ ℕ) : |(linearForm r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (abs_coeff_X_le_one _ a).trans (by norm_num)
  · exact (abs_coeff_X_le_one _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (VariableIndex r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (VariableIndex r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (VariableIndex r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (VariableIndex r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [abs_coeff_X_le_one (Sum.inl 0 : VariableIndex r) a,
                                       abs_coeff_X_le_one (Sum.inl 1 : VariableIndex r) a])

private lemma totalDegree_linearForm_le_one (r : ℕ) (v : Fin 3) : (linearForm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [linearForm, totalDegree_X]
  · simp [linearForm, totalDegree_X]
  · simp only [linearForm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

-- Combine the product of powers into a single monomial.
private lemma factorProduct_eq_monomial (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (VariableIndex r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (VariableIndex r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma totalDegree_factorProduct_le (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (VariableIndex r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (VariableIndex r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

-- Apply the two bounds to the relations and the factors from both stages.
theorem polynomial_bounds : PolynomialBounds := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have one_le_k : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => polyBound_of_degree_and_coeff hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_linearForm_le_one r v).trans one_le_k) ?_)
    exact (totalDegree_factorProduct_le r v).trans hk
  · obtain ⟨s, hs⟩ := factorProduct_eq_monomial r v
    classical
    rw [relationPoly, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := abs_coeff_linearForm_le_two r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact polyBound_of_degree_and_coeff hQ' (by simpa [stageFactor, totalDegree_X] using one_le_k)
        fun a => (abs_coeff_X_le_one _ a).trans (by norm_num)
    · exact polyBound_of_degree_and_coeff hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polyBound_of_degree_and_coeff hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact polyBound_of_degree_and_coeff hQ' ((totalDegree_linearForm_le_one r _).trans one_le_k)
        fun a => (abs_coeff_linearForm_le_two r _ a).trans (by norm_num)

end RationalAbcReading.Original
