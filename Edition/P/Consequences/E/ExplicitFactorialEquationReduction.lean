/- Reading edition
Combines factorial growth and polynomial estimates with a radical inequality to bound the
factorial index and integer argument in polynomial factorial equations.
-/

module
public import P.Consequences.E.EffectiveArithmeticCorollaryFramework

@[expose] public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

open StatementData Polynomial
open scoped Nat

private lemma twice_pow_mul_le_error_bound {b d M k j : ℕ} (hb : b ≤ d + 1)
    (hM : 1 ≤ M) (hk : k ≤ d + 1) (hj : j ≤ d + 1) :
    2 * (b ^ k * M ^ j) ≤ polynomialErrorBound d M := by
  rw [polynomialErrorBound, mul_pow]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right (by omega) hk))
    (Nat.pow_le_pow_right hM hj))

private lemma le_exponential_of_power_estimate {e n : ℕ} {K L Z r C F : ℝ} (hK : 0 ≤ K) (hL : 2 ≤ L)
    (hDataZ : 1 ≤ Z) (hr₀ : 0 ≤ r) (hr : r ≤ L * Z ^ e) (hC₁ : 1 ≤ C) (hC : C ≤ L)
    (hF₀ : 0 ≤ F) (hF : C * F ≤ Z ^ (e + 2) + r)
    (hB : Z ^ (e + 2) ≤ K * (Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) :
    F ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
  have hZPos : 0 < Z := one_pos.trans_le hDataZ
  have hProdNonneg : 0 ≤ Z * r * C * 4 ^ n := by positivity
  have hX : Z * r * C * 4 ^ n ≤ Z ^ (e + 1) * (L ^ 2 * 4 ^ n) :=
    calc Z * r * C * 4 ^ n ≤ Z * (L * Z ^ e) * L * 4 ^ n := by gcongr
      _ = Z ^ (e + 1) * (L ^ 2 * 4 ^ n) := by ring
  have hRpowEq : ((Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) ^ (2 * (e + 2)) =
      (Z * r * C * 4 ^ n) ^ (2 * e + 5) := by
    rw [← Real.rpow_mul_natCast hProdNonneg, ← Real.rpow_natCast _ (2 * e + 5)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hB (2 * (e + 2))
  rw [mul_pow, hRpowEq] at h₁
  have h₂ : Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) ≤
      Z ^ ((e + 1) * (2 * e + 5)) * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) :=
    calc Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) = (Z ^ (e + 2)) ^ (2 * (e + 2)) := by ring
      _ ≤ K ^ (2 * (e + 2)) * (Z * r * C * 4 ^ n) ^ (2 * e + 5) := h₁
      _ ≤ K ^ (2 * (e + 2)) * (Z ^ (e + 1) * (L ^ 2 * 4 ^ n)) ^ (2 * e + 5) := by gcongr
      _ = _ := by ring
  have hZPowLe : Z ^ (e + 2) ≤ K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5) :=
    (pow_le_pow_right₀ hDataZ (Nat.le_succ _)).trans (le_of_mul_le_mul_left h₂ (by positivity))
  have hZPowLe2 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ hDataZ (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC₁
    _ ≤ Z ^ (e + 2) + L * Z ^ (e + 2) := hF.trans (by gcongr; exact hr.trans (by gcongr))
    _ ≤ L ^ 2 * Z ^ (e + 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 + L ≤ L ^ 2 by nlinarith) (pow_pos hZPos (e + 2)).le
      linarith
    _ ≤ L ^ 2 * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) := by gcongr
    _ = K ^ (2 * (e + 2)) * L ^ (4 * e + 12) * 4 ^ (n * (2 * e + 5)) := by ring
    _ ≤ K ^ (2 * (e + 2)) * L ^ (9 * e + 18) * 4 ^ (n * (4 * e + 8)) := by
      gcongr <;> linarith
    _ = (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
      rw [← pow_mul, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul]
      ring

theorem factorial_equation_reduction : FactorialEquationReduction := by
  intro hG hD hV e K hK P M hP hM x n hx
  obtain ⟨hSignSpec, hApproxBound⟩ := hV P M (by omega) hM x
  rw [hP] at hSignSpec
  rw [hx, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)] at hSignSpec hApproxBound
  refine ⟨?_, hApproxBound⟩
  have ha : P.coeff (e + 2) ≠ 0 := by
    rw [← hP, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hP
  have haM : |P.coeff (e + 2)| ≤ M := hM _
  have hM₁ : 1 ≤ M := by exact_mod_cast (Int.one_le_abs ha).trans haM
  obtain ⟨L, hL⟩ : ∃ L, L = polynomialErrorBound (e + 2) M := ⟨_, rfl⟩
  suffices n ≤ L ∨ n ≤ 3 * 256 ^ (e + 2) + Nat.log 2 ((K ^ 2 * L ^ 9) ^ (e + 2)) by
    rw [factorialIndexBound, ← hL]
    omega
  by_cases hAbsLe18 : |x| ≤ M
  · left
    have h₁ : (n ! : ℤ) ≤ ((e + 3) ^ 1 * M ^ (e + 3) : ℕ) :=
      calc (n ! : ℤ) ≤ (↑(e + 2) + 1) * M * max 1 |x| ^ (e + 2) := hSignSpec
        _ ≤ (↑(e + 2) + 1) * M * M ^ (e + 2) := by
          gcongr
          exact max_le (by exact_mod_cast hM₁) hAbsLe18
        _ = _ := by push_cast; ring
    have h₂ := twice_pow_mul_le_error_bound (b := e + 3) (d := e + 2) (k := 1)
      (j := e + 3) le_rfl hM₁ (by omega) le_rfl
    have h₃ : n ! ≤ (e + 3) ^ 1 * M ^ (e + 3) := by exact_mod_cast h₁
    have := Nat.self_le_factorial n
    omega
  rw [not_le] at hAbsLe18
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hAbsLe18
    omega
  obtain ⟨c, hCDef⟩ : ∃ c : ℤ, c = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) :=
    ⟨_, rfl⟩
  obtain ⟨z, hZDef⟩ : ∃ z : ℤ, z = ((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1) :=
    ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rw [hCDef]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ ha)
  have hTwoCLeL : 2 * c.natAbs ≤ L := by
    have : (P.coeff (e + 2)).natAbs ≤ M := by
      have : ((P.coeff (e + 2)).natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact haM
      exact_mod_cast this
    rw [hL, hCDef, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))).trans
      (twice_pow_mul_le_error_bound (by omega) hM₁ (by omega) (by omega))
  have hsum : z ^ (e + 2) + (c * (n ! : ℤ) - z ^ (e + 2)) = c * (n ! : ℤ) := by ring
  by_cases hr : c * (n ! : ℤ) - z ^ (e + 2) = 0
  · left
    have := factorial_power_lt_twice_nat_abs c z (e + 2) n (by omega) hc (by linarith)
    omega
  right
  have hR : |c * (n ! : ℤ) - z ^ (e + 2)| ≤ L * |x| ^ e := by
    have := hD P e M hP hM x hx₀
    rwa [hx, ← hCDef, ← hZDef, ← hL] at this
  have hxz : |x| ≤ |z| := by
    have h₁ : 1 ≤ |P.coeff (e + 2)| := Int.one_le_abs ha
    have h₂ : |P.coeff (e + 1)| ≤ M := hM _
    have h₃ : (2 : ℤ) * |x| ≤ ((e + 2 : ℕ) : ℤ) * |P.coeff (e + 2)| * |x| := by
      gcongr
      push_cast
      nlinarith
    have h₄ := abs_sub_abs_le_abs_sub (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x) (-P.coeff (e + 1))
    rw [sub_neg_eq_add, abs_neg, ← hZDef, abs_mul, abs_mul, Nat.abs_cast] at h₄
    linarith
  have hz : z ≠ 0 := by
    rintro rfl
    exact hx₀ (abs_nonpos_iff.mp (hxz.trans_eq abs_zero))
  have hF : |c| * (n ! : ℤ) ≤ |z| ^ (e + 2) + |c * (n ! : ℤ) - z ^ (e + 2)| := by
    rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !), ← abs_mul, ← hsum, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)]
    exact abs_add_le _ _
  have hAbsCLeL : |c| ≤ L := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : c.natAbs ≤ L)
  have hL₂ : 2 ≤ L := by
    simpa [hL] using twice_pow_mul_le_error_bound (b := 1) (d := e + 2) (k := 0)
      (j := 0) (by omega) hM₁ (by omega) (by omega)
  have hB := hK z _ c (e + 2) n (by omega) hz hr hc hsum
  have key := le_exponential_of_power_estimate (F := (n ! : ℝ)) (L := (L : ℝ)) (by positivity)
    (by exact_mod_cast hL₂) (by exact_mod_cast Int.one_le_abs hz) (abs_nonneg _)
    (by exact_mod_cast hR.trans (by gcongr)) (by exact_mod_cast Int.one_le_abs hc)
    (by exact_mod_cast hAbsCLeL) (by positivity) (by exact_mod_cast hF) hB
  have hFactorialLe : n ! ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * (256 ^ (e + 2)) ^ n := by exact_mod_cast key
  exact hG n _ _ (Nat.one_le_pow _ _ (by norm_num)) hFactorialLe

end ArithmeticResults.EffectiveArithmeticCorollaries
