/- Reading edition
Shows that for a growth function G and its lift G′, the factor (28(n+1)/log 2 + 3)⁷
G(2n+2) is at most G′(n), using iterate monotonicity and polynomial domination.
-/

module
public import P.Arithmetic.C.CubicVinogradovEighthMomentStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

open ArithmeticCore.V.Vojta

namespace LiftSeventhPowerBound

private theorem add_two_le_growth_function {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)

private theorem id_le_growth_function {G : ℕ → ℕ} (hG : Good G) : id ≤ G := fun b => by
  have := add_two_le_growth_function hG b
  simp only [id]
  omega

private theorem growth_iterate_mono18 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (id_le_growth_function hG) hij b

private theorem growth_two_mul_add_two_le_iter_two {G : ℕ → ℕ} (hG : Good G) (n : ℕ) : G (2 * n + 2) ≤ G^[2] n := by
  have h : 2 * n + 2 ≤ G n := by
    refine le_trans ?_ (hG.2 n)
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Function.iterate_succ_apply'] using hG.1 h

private theorem poly_pow_seven_le_iter_four {G : ℕ → ℕ} (hG : Good G) (n : ℕ) :
    (44 * (n + 1)) ^ 7 ≤ G^[4] n := by
  set d := G^[2] n with hd
  have hBasicBound : n + 2 ≤ d := by
    have h1 := add_two_le_growth_function hG n
    have h2 : G^[1] n ≤ G^[2] n := growth_iterate_mono18 hG (by norm_num) n
    simp only [Function.iterate_one] at h2
    omega
  have hDistLe5 : 256 ≤ d := by
    have h1 : 2 ≤ G n := le_trans (by omega) (add_two_le_growth_function hG n)
    have h2 : G 2 ≤ G (G n) := hG.1 h1
    have h3 : (2 + 2) ^ (2 + 2) ≤ G 2 := hG.2 2
    simp only [hd, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    norm_num at h3
    omega
  have hGCube : (d + 2) ^ (d + 2) ≤ G^[3] n := by
    rw [Function.iterate_succ_apply']
    exact hG.2 d
  have hThreeLtFour : G^[3] n ≤ G^[4] n := growth_iterate_mono18 hG (by norm_num) n
  set e := d + 2 with he
  have hESqLower : 44 * (n + 1) ≤ e ^ 2 := by nlinarith
  calc (44 * (n + 1)) ^ 7 ≤ (e ^ 2) ^ 7 := Nat.pow_le_pow_left hESqLower 7
    _ = e ^ 14 := by rw [← pow_mul]
    _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[4] n := le_trans hGCube hThreeLtFour

private theorem log_two_factor_le_linear (n : ℕ) : 28 * (n + 1) / Real.log 2 + 3 ≤ 44 * ((n : ℝ) + 1) := by
  have hl := Real.log_two_gt_d9
  have hLowerBound : (0 : ℝ) < Real.log 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 28 * ((n : ℝ) + 1) / Real.log 2 ≤ 41 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hLowerBound]
    nlinarith
  linarith

private theorem linear_pow_seven_mul_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ G' n := by
  have hG := h.1
  set W := G^[4] n with hW
  have hM : G (2 * n + 2) ≤ W := le_trans (growth_two_mul_add_two_le_iter_two hG n) (growth_iterate_mono18 hG (by norm_num) n)
  have hK : (44 * (n + 1)) ^ 7 ≤ W := poly_pow_seven_le_iter_four hG n
  have h5 : G W = G^[5] n := (Function.iterate_succ_apply' G 4 n).symm
  calc (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ W * W := Nat.mul_le_mul hK hM
    _ ≤ (W + 2) ^ 2 := by nlinarith
    _ ≤ (W + 2) ^ (W + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G W := hG.2 W
    _ = G^[5] n := h5
    _ ≤ G^[99] n := growth_iterate_mono18 hG (by norm_num) n
    _ ≤ G' n := h.2 n

end LiftSeventhPowerBound

theorem lift_seventh_power_bound : LiftSeventhPowerBound := by
  intro G G' h n
  have hNonneg : (0 : ℝ) ≤ 28 * (n + 1) / Real.log 2 + 3 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hA := pow_le_pow_left₀ hNonneg (LiftSeventhPowerBound.log_two_factor_le_linear n) 7
  have hN : (((44 * (n + 1)) ^ 7 * G (2 * n + 2) : ℕ) : ℝ) ≤ (G' n : ℝ) := by
    exact_mod_cast LiftSeventhPowerBound.linear_pow_seven_mul_le_lift h n
  push_cast at hN
  calc (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ)
      ≤ (44 * ((n : ℝ) + 1)) ^ 7 * (G (2 * n + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ ≤ G' n := hN

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
