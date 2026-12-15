/- Reading edition
Combines auxiliary estimates with log 1728 < 8 and an explicit parameter choice to obtain
a bound with leading coefficient 6 + 1/(x + 1).
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma aux_epsilon_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 / ((36 * x + 40) + 1) := by
  positivity

private lemma aux_epsilon_lt_one_fifth {x : ℝ} (hx : 0 ≤ x) : 1 / ((36 * x + 40) + 1) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma six_plus_epsilon_of_aux_inequality {x M T L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : (1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M ≤
      (1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) :
    M ≤ (6 + 1 / (x + 1)) * (T + L) + (7 * c + 56) := by
  have hk : 0 < 36 * x + 40 + 1 := by positivity
  have hx1 : 0 < x + 1 := by positivity
  have hl : (36 * x + 40 + 1) * ((1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M) =
      (6 * x + 6) * M := by
    field_simp
    ring
  have hr : (36 * x + 40 + 1) * ((1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) =
      (36 * x + 42) * (T + 8 + L) + (36 * x + 41) * c := by
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left h hk.le
  rw [hl, hr] at hm
  have he : (6 + 1 / (x + 1)) * (T + L) = 6 * (6 * x + 7) * (T + L) / (6 * x + 6) := by
    field_simp
    ring
  rw [he, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hc]

private lemma log_1728_lt_eight : log 1728 < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have hAuxBound : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]
    norm_num
  rw [hAuxBound]
  calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

public theorem six_plus_epsilon_bound_of_estimates : FieldSzpiroAndJOfSharpInputs := by
  intro hApprox hL4 hZNonneg2 hJAux5 C hC
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * (logTameCond2 W + log |(discr F : ℝ)| / d) +
            (7 * (C d (szpiroIndex2 m) : ℝ) + 56) := by
    intro d m F _ _ hF W hW
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    have hidx : ((szpiroIndex2 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [szpiroIndex2]
    have hIndex4 := hC d (szpiroIndex2 m)
    rw [hidx] at hIndex4
    have hS := hApprox d _ _ (aux_epsilon_pos hx) (aux_epsilon_lt_one_fifth hx) hIndex4 hL4 hZNonneg2 hJAux5 F hF W hW
    exact six_plus_epsilon_of_aux_inequality hx (Nat.cast_nonneg _) hS
  constructor
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_left (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    simp only [szpiroFieldSharpConst2]
    push_cast
    linarith
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_right (logMinDisc2 W) (ht (jInv2 W) - log 1728)
    have hl := log_1728_lt_eight
    simp only [szpiroFieldSharpConst2]
    push_cast
    linarith

end ArithmeticResults
