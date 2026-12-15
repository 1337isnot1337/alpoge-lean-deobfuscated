/- Reading edition
Constructs a nonzero bivariate rational polynomial under auxiliary hypotheses with each
variable degree below 10⁵ and coefficient bound p raised to 10¹¹.
-/

module

public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def bivariateExponentPair {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma bivariate_exponent_pair_injective (D : ℕ) :
    Function.Injective (bivariateExponentPair (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [bivariateExponentPair] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [bivariateExponentPair] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma coeff_bivariatePoly2 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (bivariateOfCoeffs3 D b).coeff m = ∑ k, if bivariateExponentPair k = m then b k else 0 := by
  unfold bivariateOfCoeffs3
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [bivariateExponentPair]
  congr 1
  exact mul_one _

private lemma coeff_at_bivariate_exponent_pair (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (bivariateOfCoeffs3 D b).coeff (bivariateExponentPair k) = b k := by
  rw [coeff_bivariatePoly2, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(bivariate_exponent_pair_injective D).ne hk']
  · simp

private lemma coeff_zero_outside_exponent_grid (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), bivariateExponentPair k ≠ m) :
    (bivariateOfCoeffs3 D b).coeff m = 0 := by
  rw [coeff_bivariatePoly2]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma degreeOf_bivariatePoly_le2 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (bivariateOfCoeffs3 D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), bivariateExponentPair k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [bivariateExponentPair] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [bivariateExponentPair] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (coeff_zero_outside_exponent_grid D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma coeff_bound_of_integer_grid (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    HasBoundedIntegerCoeffs H (bivariateOfCoeffs3 D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), bivariateExponentPair k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, coeff_at_bivariate_exponent_pair D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using coeff_zero_outside_exponent_grid D _ m h, by simpa using hH⟩

private lemma auxiliary_coeff_power_le (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
    (ha : a ≤ (p : ℝ) ^ (10 * 10 ^ 9)) :
    (((10 ^ 10 : ℕ) : ℝ) * max 1 a) ^ (((4 * 10 ^ 9 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) - (4 * 10 ^ 9 : ℕ)))
      ≤ (p : ℝ) ^ 10 ^ 11 := by
  rw [show ((10 ^ 10 : ℕ) : ℝ) = 10 ^ 10 by norm_num,
    show ((4 * 10 ^ 9 : ℕ) : ℝ) = 4 * 10 ^ 9 by norm_num]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : max 1 a ≤ (p : ℝ) ^ (10 * 10 ^ 9) := max_le (one_le_pow₀ hp1) ha
  have hx : (1 : ℝ) ≤ 10 ^ 10 * max 1 a := by
    have := le_max_left (1 : ℝ) a
    nlinarith
  calc ((10 ^ 10 : ℝ) * max 1 a) ^ ((4 * 10 ^ 9 : ℝ) / (10 ^ 10 - 4 * 10 ^ 9))
      ≤ ((10 ^ 10 : ℝ) * max 1 a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = 10 ^ 10 * max 1 a := Real.rpow_one _
    _ ≤ (p : ℝ) ^ 34 * (p : ℝ) ^ (10 * 10 ^ 9) := by
        have hThreeLtFour : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul hThreeLtFour hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem exists_bounded_auxiliary_polynomial : SmallAuxiliaryPolynomialExists := by
  intro hCoeffBound hNondeg hMapEq2 p hp hpSize
  obtain ⟨A, hA, hKer⟩ := hMapEq2 hCoeffBound hNondeg p 99999 (10 ^ 9) hp hpSize (by norm_num) (by norm_num)
  have hCardTarget : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have hCardSource : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, hPos12, htA, htBound6⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [hCardTarget, hCardSource]; norm_num)
      (by rw [hCardTarget]; norm_num)
  rw [hCardTarget, hCardSource] at htBound6
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (htBound6.trans ?_)
    exact auxiliary_coeff_power_le p hp.two_le _ hAn
  refine ⟨bivariateOfCoeffs3 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    coeff_bound_of_integer_grid 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact hPos12 (funext h)
    intro h
    have := coeff_at_bivariate_exponent_pair 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (degreeOf_bivariatePoly_le2 99999 _ i) (by norm_num)
  · refine (hKer _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end ArithmeticResults
