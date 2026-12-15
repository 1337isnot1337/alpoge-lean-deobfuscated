/- Reading edition
Derives polynomial growth, logarithmic, and approximation error bounds from a scale window
whose endpoints lie near a parameter between a large power of T and exp T.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.growth8

def to_exp_poly (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_scale_exponent (c : ℕ) : 1 ≤ to_exp_poly c := by
  unfold to_exp_poly; nlinarith [Nat.zero_le c]

theorem le_scale_exponent_of_quadratic (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ to_exp_poly c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem le_scale_exponent_of_linear (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ to_exp_poly c :=
  le_scale_exponent_of_quadratic c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem hundred_mul_sq_le_pow_nine {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem pow_scale_le_pow_nine_mul {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hundred_mul_sq_le_pow_nine hT) K

theorem pow_le_pow_of_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem two_mul_pow_le_pow2 {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure Data2 (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ to_exp_poly c ≤ lam
  hLoLower2 : 0.96 * lam < lo
  hLoLtHi : lo < hi
  hi_lt : hi < 1.09 * lam
  hLamLeExp : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace Data2

variable {c : ℕ} {T lam lo hi S : ℝ} (h : Data2 c T lam lo hi S)
include h

theorem one_le_T : 1 ≤ T := by linarith [h.two_le]

theorem T_le_lam : T ≤ lam := by
  have := pow_le_pow_right₀ h.one_le_T (one_le_scale_exponent c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem two_le_lam : 2 ≤ lam := h.two_le.trans h.T_le_lam

theorem lo_pos : 0 < lo := by linarith [h.hLoLower2, h.two_le_lam]

theorem one_le_lo : 1 ≤ lo := by linarith [h.hLoLower2, h.two_le_lam]

theorem one_le_hi : 1 ≤ hi := by linarith [h.one_le_lo, h.hLoLtHi]

theorem hi_le_two_mul_lam : hi ≤ 2 * lam := by linarith [h.hi_lt, h.two_le_lam]

theorem hi_le_lam_sq : hi ≤ lam ^ 2 := by nlinarith [h.hi_le_two_mul_lam, h.two_le_lam]

theorem hi_lt_two_mul_lo : hi < 2 * lo := by linarith [h.hi_lt, h.hLoLower2, h.two_le_lam]

theorem scale_le_pow : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ pow_scale_le_pow_nine_mul h.two_le _

theorem hundred_mul_T_sq_le_S : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem one_le_S : 1 ≤ S := by nlinarith [h.hundred_mul_T_sq_le_S, h.two_le]

theorem T_le_S : T ≤ S := by nlinarith [h.hundred_mul_T_sq_le_S, h.two_le]

theorem S_le_lam_pow : S ≤ lam ^ (9 * (c + 1)) :=
  h.scale_le_pow.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.T_le_lam _)

theorem hi_mul_S_le_lam_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.S_le_lam_pow h.hi_le_lam_sq (by linarith [h.one_le_hi]) (pow_nonneg (by linarith [h.two_le_lam]) _)

theorem one_le_hi_mul_S : 1 ≤ hi * S := by nlinarith [h.one_le_hi, h.one_le_S]

theorem lam_le_lam_pow_scale_exponent : lam ≤ lam ^ to_exp_poly c :=
  le_self_pow₀ (by linarith [h.two_le_lam]) (by have := one_le_scale_exponent c; omega)

theorem hi_S_pow_fifty_pow_thousand_le : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ to_exp_poly c := by
  rw [← pow_mul]
  exact pow_le_pow_of_mul_le (by linarith [h.two_le_lam]) (by linarith [h.one_le_hi_mul_S]) h.hi_mul_S_le_lam_pow
    (le_scale_exponent_of_quadratic c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem S_pow_fifty_le_hi_S_pow_fifty : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.one_le_S]) (by nlinarith [h.one_le_hi, h.one_le_S]) 50

theorem S_pow_c_le_T_pow_scale_exponent : S ^ c ≤ T ^ to_exp_poly c :=
  pow_le_pow_of_mul_le h.one_le_T (by linarith [h.one_le_S]) h.scale_le_pow (le_scale_exponent_of_quadratic c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem dyadic_window_pow_le_lo : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lo_pos]
    nlinarith [mul_le_mul_of_nonneg_left h.hi_lt_two_mul_lo.le (by linarith [h.one_le_S] : (0 : ℝ) ≤ S)]
  have hTPowNonneg : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.scale_le_pow, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.one_le_S]) (by linarith [h.one_le_hi])) h.lo_pos.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    pow_le_pow_of_mul_le h.one_le_T h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ to_exp_poly c :=
    two_mul_pow_le_pow2 h.two_le (le_scale_exponent_of_quadratic c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.hLoLower2, h.pow_le, h.two_le_lam]

theorem two_mul_hi_S_pow_c_le_lam_pow : 2 * (hi * S) ^ c ≤ lam ^ to_exp_poly c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    pow_le_pow_of_mul_le (by linarith [h.two_le_lam]) (by linarith [h.one_le_hi_mul_S]) h.hi_mul_S_le_lam_pow le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ to_exp_poly c :=
    two_mul_pow_le_pow2 h.two_le_lam (le_scale_exponent_of_quadratic c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem hi_S_pow_c_le_lam_pow : (hi * S) ^ c ≤ lam ^ to_exp_poly c := by
  have := h.two_mul_hi_S_pow_c_le_lam_pow
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.one_le_hi_mul_S]) c
  linarith

theorem four_mul_S_pow_twenty_le_lam_pow : 4 * S ^ 20 ≤ lam ^ to_exp_poly c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    pow_le_pow_of_mul_le h.one_le_T (by linarith [h.one_le_S]) h.scale_le_pow le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ to_exp_poly c :=
    pow_le_pow_right₀ h.one_le_T (le_scale_exponent_of_linear c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.lam_le_lam_pow_scale_exponent]

theorem cube_add_one_le_pow : S ^ 3 + 1 ≤ T ^ to_exp_poly c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    pow_le_pow_of_mul_le h.one_le_T (by linarith [h.one_le_S]) h.scale_le_pow le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.one_le_S
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ to_exp_poly c :=
    two_mul_pow_le_pow2 h.two_le (le_scale_exponent_of_linear c (A := 28) (by norm_num) (by omega))
  linarith

theorem scale_base_pow_c_le_S : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem hi_mul_pow_add_pow_le : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ to_exp_poly c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    pow_le_pow_of_mul_le h.one_le_T (by linarith [h.one_le_S]) h.scale_le_pow le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ to_exp_poly c :=
    two_mul_pow_le_pow2 h.two_le (le_scale_exponent_of_linear c (A := 271) (by norm_num) (by omega))
  have hSLePowThirty : S ≤ S ^ 30 := le_self_pow₀ h.one_le_S (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.scale_base_pow_c_le_S.trans hSLePowThirty) (by linarith [h.one_le_hi])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ to_exp_poly c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.two_le_lam])
  nlinarith [h.two_le_lam]

theorem hi_mul_base_pow_c_le_hi_S_pow_fifty : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.scale_base_pow_c_le_S (by linarith [h.one_le_hi])).trans
    (le_self_pow₀ h.one_le_hi_mul_S (by norm_num))

theorem log_lam_le_T : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_lam])).2 h.hLamLeExp

theorem ten_pow_five_le_T : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ to_exp_poly c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (to_exp_poly c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ to_exp_poly c := by
    have : 10 ^ 6 ≤ to_exp_poly c := le_scale_exponent_of_quadratic c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have h6 : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (to_exp_poly c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.log_lam_le_T]

theorem log_hi_S_pow_fifty_le_S : Real.log ((hi * S) ^ 50) ≤ S := by
  have hBase42 := h.ten_pow_five_le_T
  have hS := h.hundred_mul_T_sq_le_S
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_hi]) (by linarith [h.one_le_S])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_hi]) h.hi_le_two_mul_lam
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_lam])] at e
    linarith [h.log_lam_le_T, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.one_le_S]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 hBase42) (by linarith : (0 : ℝ) ≤ T)]

theorem sqrt_inv_add_le_inv_four_T : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have hBase42 := h.ten_pow_five_le_T
  have hS := h.hundred_mul_T_sq_le_S
  have hTPos4 : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem four_mul_error_le_inv_two_T : 4 * hKBound6 (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have hBase42 := h.ten_pow_five_le_T
  have hTPos4 : 0 < T := by linarith
  unfold hKBound6
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTPos4.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hInvFourthMulT : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have hInvEightTSq : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [hInvFourthMulT, hInvEightTSq]
    have h6 : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem tau_S_le_inv_T_pow_four : tau2 S ≤ (T ^ 4)⁻¹ := by
  unfold tau2
  rw [inv_pow]
  have hTPos4 : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ hTPos4.le h.T_le_S 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.one_le_S (by norm_num)

theorem inv_T_pow_four_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_T_pow_scale_le_inv_S_pow_c : (T ^ to_exp_poly c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.one_le_S]) c) h.S_pow_c_le_T_pow_scale_exponent

end Data2

end ZeroEstimates.growth8
