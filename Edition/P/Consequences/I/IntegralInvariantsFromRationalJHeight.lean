/- Reading edition
Computes rational j-height from coprime integral invariants and uses vanishing conductor
support to bound both |c4|³ and |Δ| for exceptional curves.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData NumberField Real Module WeierstrassCurve

private lemma num_den_abs_of_coprime_div {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    ((a : ℚ) / b).num.natAbs = a.natAbs ∧ ((a : ℚ) / b).den = b.natAbs := by
  have hcop : Nat.Coprime (b.sign * a).natAbs |b|.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, one_mul, Int.natAbs_abs]
    exact Int.isCoprime_iff_gcd_eq_one.mp hab
  have heq : (a : ℚ) / b = ((b.sign * a : ℤ) : ℚ) / ((|b| : ℤ) : ℚ) := by
    rcases hb.lt_or_gt with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
      push_cast
      rw [neg_one_mul, neg_div_neg_eq]
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, one_mul]
  have hpos : 0 < |b| := abs_pos.mpr hb
  rw [heq, Rat.num_div_eq_of_coprime hpos hcop]
  refine ⟨by rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, one_mul], ?_⟩
  have := Rat.den_div_eq_of_coprime hpos hcop
  rw [← Int.natAbs_abs b]
  omega

private lemma jInv_baseChange_rat (W : WeierstrassCurve ℤ) :
    jInv2 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv2, baseChange, map_c₄, map_Δ]

private lemma j_height_eq_log_max_of_coprime {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hcop : IsCoprime W.Δ W.c₄) :
    ht (jInv2 (W.baseChange ℚ)) = log (max (W.c₄.natAbs ^ 3) W.Δ.natAbs : ℕ) := by
  obtain ⟨hnum, hden⟩ := num_den_abs_of_coprime_div hΔ hcop.symm.pow_left
  rw [ht, Rat.logHeight₁_eq_log_max, finrank_self, Nat.cast_one, div_one, jInv_baseChange_rat, hnum,
    hden, Int.natAbs_pow]

theorem integral_bounds_of_j_height_bound : IntegralBoundsFromExceptionalHeight := by
  intro hSemiconj B hB W p hΔ hcop hp hComboSwap hUpper
  have hDeltaQNeZero : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have hBaseChange := hB ℚ (W.baseChange ℚ) p hDeltaQNeZero hp hComboSwap hUpper
  rw [hSemiconj W hΔ hcop, finrank_self, discr_rat, j_height_eq_log_max_of_coprime hΔ hcop] at hBaseChange
  simp only [mul_zero, zero_add, Int.cast_one, abs_one, log_one, add_zero, mul_one] at hBaseChange
  set M := max (W.c₄.natAbs ^ 3) W.Δ.natAbs
  have hM : 0 < (M : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hΔ).trans_le (le_max_right _ _)
  have hle : (M : ℝ) ≤ 3 ^ B 1 := by
    calc (M : ℝ) ≤ exp (B 1) := (log_le_iff_le_exp hM).mp hBaseChange
      _ = exp 1 ^ B 1 := by rw [← exp_nat_mul, mul_one]
      _ ≤ 3 ^ B 1 := by gcongr; exact exp_one_lt_three.le
  have hle' : M ≤ 3 ^ B 1 := by exact_mod_cast hle
  exact ⟨(le_max_left _ _).trans hle', (le_max_right _ _).trans hle'⟩

end ArithmeticResults.EllipticArithmetic
