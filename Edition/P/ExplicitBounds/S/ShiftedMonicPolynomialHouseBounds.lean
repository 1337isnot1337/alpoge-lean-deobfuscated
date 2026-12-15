/- Reading edition
Bounds logarithmic coefficient houses of the monic polynomial obtained by shifted
reciprocal substitution using the original degree, coefficient houses, and shift bound.
-/

import P.ExplicitBounds.M.MonicShiftedReciprocalTransform
import P.ExplicitBounds.S.ShiftedReciprocalMonicTransformation
import P.ExplicitBounds.B.BivariateHouseNorm

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

private theorem coeff_coeff_nested_polynomial {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) (j k : ℕ) :
    ((toIteratedPolynomial G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun u a => ?_) (fun p q hp hq => ?_)
  · have hu : toIteratedPolynomial (MvPolynomial.monomial u a) = C (C a * X ^ u 0) * X ^ u 1 := by
      rw [toIteratedPolynomial, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        C_mul, C_pow]
      ring
    have key : u = Finsupp.single 0 k + Finsupp.single 1 j ↔ u 0 = k ∧ u 1 = j := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h0, h1⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hu, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h1 : j = u 1
    · rw [ite_eq_left h1, coeff_C_mul_X_pow]
      by_cases h0 : k = u 0
      · rw [ite_eq_left h0, ite_eq_left (key.mpr ⟨h0.symm, h1.symm⟩)]
      · rw [ite_eq_right h0, ite_eq_right fun h => h0 (key.mp h).1.symm]
    · rw [ite_eq_right h1, coeff_zero, ite_eq_right fun h => h1 (key.mp h).2.symm]
  · rw [toIteratedPolynomial, MvPolynomial.eval₂_add, ← toIteratedPolynomial, ← toIteratedPolynomial, coeff_add, coeff_add, hp, hq]
    simp

variable {K : Type} [Field K] [NumberField K]

private theorem house_integral_natCast (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

private theorem bivariate_house_norm_zero : bivariateHouseNorm (0 : (𝓞 K)[X][X]) = 0 := by
  simp [bivariateHouseNorm]

private theorem bivariate_house_norm_one_le : bivariateHouseNorm (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using bivariate_house_norm_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem house_norm_C_monomial (n : ℕ) (a : 𝓞 K) : bivariateHouseNorm (C (monomial n a)) =
    house (a : K) := by
  rw [bivariate_house_norm_C]
  rw [Finset.sum_subset (support_monomial_subset n a) fun m _ hm => by
    rw [notMem_support_iff.mp hm]
    simp [house]]
  rw [Finset.sum_singleton, coeff_monomial_same]

private theorem house_norm_shifted_reciprocal_le (δ e : ℕ) (p : (𝓞 K)[X]) {M : ℝ}
    (hM : ∀ k, house ((p.coeff k : 𝓞 K) : K) ≤ M) :
    bivariateHouseNorm (C (shiftedReciprocal δ (e : 𝓞 K) p)) ≤ (δ + 1) * M * (e + 1) ^ δ := by
  have hMNonneg : 0 ≤ M := (house_nonneg _).trans (hM 0)
  have he : (0 : ℝ) ≤ e := e.cast_nonneg
  have hLinearBound : bivariateHouseNorm (C (C (e : 𝓞 K) * X + 1)) ≤ e + 1 := by
    calc bivariateHouseNorm (C (C (e : 𝓞 K) * X + 1)) = bivariateHouseNorm (C (monomial 1 (e : 𝓞 K)) + 1) := by
          rw [C_mul_X_eq_monomial, map_add, map_one]
      _ ≤ bivariateHouseNorm (C (monomial 1 (e : 𝓞 K))) + bivariateHouseNorm 1 := bivariate_house_norm_add_le _ _
      _ ≤ e + 1 := by
          rw [house_norm_C_monomial, house_integral_natCast]
          linarith [bivariate_house_norm_one_le (K := K)]
  have hX (m : ℕ) : bivariateHouseNorm (C (X : (𝓞 K)[X]) ^ m) ≤ 1 := by
    refine (bivariate_house_norm_pow_le _ m).trans ?_
    rw [← monomial_one_one_eq_X, house_norm_C_monomial]
    have h1 : house (1 : K) = 1 := by simpa using house_integral_natCast (K := K) 1
    simp [h1]
  rw [shiftedReciprocal, map_sum]
  calc bivariateHouseNorm (∑ k ∈ Finset.range (δ + 1), C
        (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k)))
      ≤ ∑ k ∈ Finset.range (δ + 1),
          bivariateHouseNorm (C (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k))) :=
        Finset.le_sum_of_subadditive bivariateHouseNorm bivariate_house_norm_zero.le bivariate_house_norm_add_le _ _
    _ ≤ ∑ _k ∈ Finset.range (δ + 1), M * (e + 1) ^ δ := Finset.sum_le_sum fun k hk => by
        have hPowerBound : bivariateHouseNorm (C (C (e : 𝓞 K) * X + 1) ^ k) ≤ (e + 1) ^ δ :=
          (bivariate_house_norm_pow_le _ k).trans <| (pow_le_pow_left₀ (by positivity)
            (max_le (by linarith) hLinearBound) k).trans
            (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        rw [map_mul, map_mul, map_pow, map_pow]
        calc _ ≤ bivariateHouseNorm (C (C (p.coeff k))) * bivariateHouseNorm (C (C (e : 𝓞 K) * X + 1) ^ k) *
              bivariateHouseNorm (C X ^ (δ - k)) :=
              (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bivariate_house_norm_mul_le _ _)
                  (bivariate_house_norm_nonneg _))
          _ ≤ M * (e + 1) ^ δ * 1 := by
              refine mul_le_mul (mul_le_mul ?_ hPowerBound (bivariate_house_norm_nonneg _) hMNonneg) (hX _)
                  (bivariate_house_norm_nonneg _)
                (by positivity)
              rw [← monomial_zero_left (a := p.coeff k), house_norm_C_monomial]
              exact hM k
          _ = M * (e + 1) ^ δ := mul_one _
    _ = (δ + 1) * M * (e + 1) ^ δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private theorem quadratic_shift_bound_le_exp (δ : ℝ) (hδ : 0 ≤ δ) : 2 * δ ^ 2 + δ + 1 ≤
    Real.exp (δ + 1) := by
  have h := Real.sum_le_exp_of_nonneg (x := δ + 1) (by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  push_cast at h
  nlinarith [mul_nonneg (sq_nonneg (δ - 3)) hδ]

theorem shifted_monic_log_house_le (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ monomialIndex, Real.log (max 1 (house ((G₀.coeff monomialIndex : 𝓞 K) : K))) ≤ L) {e : ℕ}
    (he : e ≤ 2 * δ ^ 2 + δ)
    (i j : ℕ) :
    Real.log (max 1 (house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K))) ≤
        (δ + 2) ^ 3 * (L + 1) := by
  set N := (toIteratedPolynomial G₀).natDegree with hN
  have hNLeDelta : N ≤ δ := (nested_natDegree_le_totalDegree G₀).trans hδ
  have hd : (0 : ℝ) ≤ δ := δ.cast_nonneg
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have hCoeffHouseBound (m k : ℕ) : house ((((toIteratedPolynomial G₀).coeff m).coeff k : 𝓞 K) : K) ≤ Real.exp L := by
    have h := hG (Finsupp.single 0 k + Finsupp.single 1 m)
    rw [← coeff_coeff_nested_polynomial, Real.log_le_iff_le_exp
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  set B : ℝ := (δ + 1) * Real.exp L * (e + 1) ^ δ with hB
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ ((e : ℝ) + 1) ^ δ := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L := Real.one_le_exp hL
    have h3 : (1 : ℝ) ≤ δ + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ B := mul_le_mul (mul_le_mul h3 h2 zero_le_one (by linarith)) h1 zero_le_one
          (by positivity)
  have hS (m : ℕ) : bivariateHouseNorm (C (shiftedReciprocal δ (e : 𝓞 K) ((toIteratedPolynomial G₀).coeff m))) ≤ B :=
    house_norm_shifted_reciprocal_le δ e _ (hCoeffHouseBound m)
  have hcoeff : (monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i = (if i = N then 1 else 0) +
      (if i ∈ Finset.range N then shiftedReciprocal δ (e : 𝓞 K) ((toIteratedPolynomial G₀).coeff i) *
        shiftedReciprocal δ (e : 𝓞 K) (toIteratedPolynomial G₀).leadingCoeff ^ (N - 1 - i) else 0) := by
    rw [monicShiftedReciprocal, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hq : bivariateHouseNorm (C ((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i)) ≤ B ^ δ := by
    rw [hcoeff]
    rcases lt_trichotomy i N with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left (Finset.mem_range.mpr h), zero_add, map_mul, map_pow]
      calc _ ≤ bivariateHouseNorm (C (shiftedReciprocal δ (e : 𝓞 K) ((toIteratedPolynomial G₀).coeff i))) *
            bivariateHouseNorm (C (shiftedReciprocal δ (e : 𝓞 K) (toIteratedPolynomial G₀).leadingCoeff) ^ (N - 1 - i)) :=
                bivariate_house_norm_mul_le _ _
        _ ≤ B * B ^ (N - 1 - i) := mul_le_mul (hS i)
            ((bivariate_house_norm_pow_le _ _).trans (pow_le_pow_left₀ (by positivity) (max_le hB1 (hS N)) _))
            (bivariate_house_norm_nonneg _) (by positivity)
        _ = B ^ (N - 1 - i + 1) := (pow_succ' B _).symm
        _ ≤ B ^ δ := pow_le_pow_right₀ hB1 (by omega)
    · rw [ite_eq_left h, ite_eq_right (by simp [h]), add_zero, map_one]
      exact bivariate_house_norm_one_le.trans (one_le_pow₀ hB1)
    · rw [ite_eq_right h.ne', ite_eq_right (by simp; omega), add_zero, map_zero, bivariate_house_norm_zero]
      positivity
  have hh : house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K) ≤ B ^ δ := by
    have h := house_coeff_le_bivariate_house_norm (C ((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i)) 0 j
    rw [coeff_C_zero] at h
    exact h.trans hq
  have h1 : Real.log (δ + 1) ≤ δ := by
    linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
  have h2 : Real.log (e + 1) ≤ δ + 1 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : (e : ℝ) ≤ 2 * δ ^ 2 + δ := by exact_mod_cast he
    linarith [quadratic_shift_bound_le_exp (δ : ℝ) hd]
  calc Real.log (max 1 (house ((((monicShiftedReciprocal δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K)))
      ≤ Real.log (B ^ δ) := Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hh)
    _ = δ * (Real.log (δ + 1) + L + δ * Real.log (e + 1)) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    _ ≤ δ * (δ + L + δ * (δ + 1)) := by gcongr
    _ ≤ (δ + 2) ^ 3 * (L + 1) := by
        nlinarith [mul_nonneg (pow_nonneg hd 3) hL, mul_nonneg (pow_nonneg hd 2) hL,
            mul_nonneg hd hL,
          pow_nonneg hd 2, pow_nonneg hd 3]

end ArithBounds.FunctionFieldReduction
