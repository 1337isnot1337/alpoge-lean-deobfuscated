/- Reading edition
Shows that integral x-coordinates have naive height log max(|X|,1), bounds canonical
heights linearly in the coefficient height, and assembles these estimates into an explicit
bound for integral points.
-/

module
public import P.Consequences.E.EllipticDivisibilityExplicitStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real WeierstrassCurve

private theorem log_coeff_height_pos (A B : ℤ) : 0 < shortCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private theorem log_max_abs_le_coeff_height (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ shortCurveHeight A B := by
  unfold shortCurveHeight
  apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hA : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA
      have h2 : (1 : ℝ) ≤ |(A : ℝ)| ^ 2 := one_le_pow₀ h1
      nlinarith [abs_nonneg (A : ℝ)]
  have hB : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
      rw [← sq_abs]
      nlinarith
  exact max_le_max (max_le_max hA hB) le_rfl

private theorem isInt_of_sq_eq_int {q : ℚ} {m : ℤ} (h : q ^ 2 = m) :
    ∃ k : ℤ, q = k := by
  have hden : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]
    simp
  have h1 : q.den = 1 := by
    simpa using hden
  exact ⟨q.num, ((Rat.den_eq_one_iff q).1 h1).symm⟩

private theorem short_cubic_eq_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h' := (Affine.equation_iff x y).1 h.1
  simpa [shortWeierstrassCurve] using h'

private theorem naive_height_some_intCast {A B X : ℤ} {y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular (X : ℚ) y) :
    (Affine.Point.some (X : ℚ) y h : ShortCurvePoint A B).naiveHeight =
      Real.log (max |(X : ℝ)| 1) := by
  rw [Affine.Point.naiveHeight_eq_logHeight₁]
  simp [Affine.Point.xRep, Rat.logHeight₁_eq_log_max]

private theorem canonical_height_le_of_pred {c : ℕ} {C : ℝ} (hc : IntegralPointHeightBound c)
    (hC : HeightDifferenceBound C) {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0) (Q : ShortCurvePoint A B)
    (hQ : hasIntegralX Q) :
    canonicalHeight4 Q ≤ ((c : ℝ) + C) * shortCurveHeight A B := by
  have hApprox2 := (abs_le.1 (hC A B hD Q)).2
  have hNaiveHeightBound : Q.naiveHeight ≤ (c : ℝ) * shortCurveHeight A B := by
    cases Q with
    | zero => exact hQ.elim
    | some x y h =>
      obtain ⟨X, rfl⟩ := hQ
      obtain ⟨Y, rfl⟩ := isInt_of_sq_eq_int (m := X ^ 3 + A * X + B)
        (by rw [short_cubic_eq_of_nonsingular h]; push_cast; ring)
      have hYX : Y ^ 2 = X ^ 3 + A * X + B := by exact_mod_cast short_cubic_eq_of_nonsingular h
      rw [naive_height_some_intCast]
      have hL := hc A B X Y hD hYX _ (le_max_left _ _) (le_max_right _ _)
      calc Real.log (max |(X : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hL
        _ ≤ (c : ℝ) * shortCurveHeight A B :=
          mul_le_mul_of_nonneg_left (log_max_abs_le_coeff_height A B) (Nat.cast_nonneg _)
  linarith

theorem integral_point_bound_corollary : IntegralMultipleOfHeightBounds := by
  intro c D hH hComparison13 hHeightLower hHL A B hD hR P hP n hn
  obtain ⟨hc, hGenCond⟩ := hHeightLower
  have hDPos : (0 : ℝ) < D := one_div_pos.mp hc
  have hIndexJ := log_coeff_height_pos A B
  have h1 := hGenCond A B hD hR P hP
  have h2 := hH.2.1 A B hD P n
  have h3 := canonical_height_le_of_pred hHL hComparison13 hD (n • P) hn
  have h4 : ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * shortCurveHeight A B ≤
      ((c : ℝ) + heightDiffConstant) * shortCurveHeight A B :=
    calc ((n : ℝ) ^ 2 * (1 / (D : ℝ))) * shortCurveHeight A B
        = (n : ℝ) ^ 2 * (1 / (D : ℝ) * shortCurveHeight A B) := by ring
      _ ≤ (n : ℝ) ^ 2 * canonicalHeight4 P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = canonicalHeight4 (n • P) := h2.symm
      _ ≤ ((c : ℝ) + heightDiffConstant) * shortCurveHeight A B := h3
  have h5 : (n : ℝ) ^ 2 ≤ ((c : ℝ) + heightDiffConstant) * D := by
    have h6 := le_of_mul_le_mul_right h4 hIndexJ
    rwa [← div_eq_mul_one_div, div_le_iff₀ hDPos] at h6
  have h7 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_le_self_sq n
  have hAux2 : (n.natAbs : ℝ) ≤ (((c + heightDiffConstant) * D : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hAux2

end ArithmeticResults
