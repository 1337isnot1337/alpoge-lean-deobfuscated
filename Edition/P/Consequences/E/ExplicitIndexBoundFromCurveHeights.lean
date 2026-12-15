/- Reading edition
Combines quadratic height growth, denominator radical estimates and divisibility bounds to
obtain an explicit index bound for multiples of a rational point of infinite order.
-/

module
public import P.Consequences.E.EllipticDivisibilityExplicitStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real WeierstrassCurve

private theorem curve_log_height_pos (A B : ℤ) : 0 < shortCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem short_cubic_eq_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [shortWeierstrassCurve] using h1

private theorem nsmul_ne_zero_of_not_finite_order {A B : ℤ} {P : ShortCurvePoint A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem point_den_ne_zero_of_ne_zero {A B : ℤ} {Q : ShortCurvePoint A B} (hQ : Q ≠ 0) : xDenominator Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem log_point_den_le_naive_height {A B : ℤ} (Q : ShortCurvePoint A B) :
    Real.log (xDenominator Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [xDenominator, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [xDenominator, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem canonical_height_nsmul (hQ : CanonicalHeightQuadraticity) {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0)
    (P : ShortCurvePoint A B) (k : ℕ) : canonicalHeight4 (k • P) = (k : ℝ) ^ 2 * canonicalHeight4 P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem naive_height_le_radical_of_double_ne {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (abcRadical x.den) + C₂ * shortCurveHeight A B)
    {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0) {Q : ShortCurvePoint A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (abcRadical (xDenominator Q)) + C₂ * shortCurveHeight A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, shortWeierstrassCurve]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (short_cubic_eq_of_nonsingular h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [xDenominator, Matrix.cons_val_zero]
    linarith

private theorem twice_log_radical_le_sum_logs {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : abcRadical D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (abcRadical D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have hProdNe : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hProdNe) h
  have hRadPos : 0 < abcRadical D := by
    unfold abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hRadPosReal : (0 : ℝ) < abcRadical D := by exact_mod_cast hRadPos
  calc 2 * Real.log (abcRadical D) = Real.log ((abcRadical D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos hRadPosReal 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem logb_two_nat_le_self {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem index_sq_le_of_height_bounds {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (hIndexJ : 0 < J)
    (hx : 1 ≤ x) (hcJLeH : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (hkNonneg11 : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc hIndexJ).le.trans hcJLeH
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have hC1Le : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) hIndexJ.le
  have hC2Le5 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) hIndexJ.le
  have hNegC1Le : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) hIndexJ.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left hC1Le hkNonneg11).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) hIndexJ.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left hcJLeH hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 hIndexJ
  have hXSq : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have hBound : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem le_twice_of_sq_le_mul_one_add {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem index_bound_constant_eq_nat (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(heightDiffConstant : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [heightDiffConstant, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem explicit_index_bound_of_heights : PrimitiveDivisorOfHeightBounds := by
  intro D E hH hC₁ hC₂ hDivision2 hHeightDiff hHeightLower
  obtain ⟨hc, hRest10⟩ := hHeightLower
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra hNonzero
  push Not at hNonzero
  have hDiv := hDivision2 A B hd P hP n hn2 hNonzero
  have hIndexJ := curve_log_height_pos A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact nsmul_ne_zero_of_not_finite_order hP (by omega)
  have hL := naive_height_le_radical_of_double_ne hC₂ hd h2n
  have hHeightIneq : (n : ℝ) ^ 2 * canonicalHeight4 P - (heightDiffConstant : ℝ) * shortCurveHeight A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [canonical_height_nsmul hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, xDenominator ((n / l) • P) ≠ 0 := fun l hl =>
    point_den_ne_zero_of_ne_zero (nsmul_ne_zero_of_not_finite_order hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have hMain := twice_log_radical_le_sum_logs hnz hDiv
  have hSumLogHeightLe : ∑ l ∈ n.primeFactors, Real.log (xDenominator ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * canonicalHeight4 P * (1 / (l : ℝ) ^ 2) +
        (heightDiffConstant : ℝ) * shortCurveHeight A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have hHeightLower2 := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [canonical_height_nsmul hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at hHeightLower2
    have hPointBound := log_point_den_le_naive_height ((n / l) • P)
    have hlNe : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * canonicalHeight4 P =
        (n : ℝ) ^ 2 * canonicalHeight4 P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hSumLogHeightLe
  obtain ⟨hS, hcard⟩ := hHeightDiff n (by omega)
  have hCardLe : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (logb_two_nat_le_self (by omega))
  have hbound := index_sq_le_of_height_bounds hc hIndexJ hx1 (hRest10 A B hd hr P hP) hS hCardLe
    (Nat.cast_nonneg _) hL hHeightIneq (hMain.trans hSumLogHeightLe)
  have hle := le_twice_of_sq_le_mul_one_add hx1 hbound
  rw [index_bound_constant_eq_nat] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end ArithmeticResults
