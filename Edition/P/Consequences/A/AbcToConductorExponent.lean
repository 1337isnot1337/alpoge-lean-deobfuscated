/- Reading edition
Uses positivity of the weighted radical, the numeric fact log 6 < 2 and an exponent
identity to pass from an abc-type inequality to a conductor exponent bound.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private lemma abc_mono_constant {ε K K' : ℝ} (h : AbcInequalityAt ε K) (hK : K ≤ K') : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma weighted_radical_pos (W : WeierstrassCurve ℤ) : 0 < (curveWeightedRadical W : ℝ) := by
  unfold curveWeightedRadical weightedRadical
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma log_six_lt_two : log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma exponent_algebra_identity (m : ℕ) (k L : ℝ) :
    (k + (1 + 1 / (3 * (m : ℝ) + 8)) * (log 36 + L)) / (2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8)))) =
      (3 * m + 8) / (6 * m + 6) * k + (1 / 2 + 1 / ((m : ℝ) + 1)) * (log 36 + L) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hAuxBound : (3 * (m : ℝ) + 8) ≠ 0 := by positivity
  have h6 : (6 * (m : ℝ) + 6) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hden : 2 * (1 - 5 * (1 / (3 * (m : ℝ) + 8))) = (6 * m + 6) / (3 * m + 8) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem conductor_bound_of_abc : FifthPrimaryOfFaltingsBound := by
  intro hApprox K hK m W hΔ hMin2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((heightIndexShift m : ℕ) : ℝ) + 1 = 3 * m + 8 := by
    simp only [heightIndexShift]
    push_cast
    ring
  set K' : ℝ := max ((K (heightIndexShift m) : ℕ) : ℝ) 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hEstimate20 : AbcInequalityAt (1 / (3 * (m : ℝ) + 8)) K' := by
    rw [← hn]
    exact abc_mono_constant (hK (heightIndexShift m)) (le_max_left _ _)
  have hε0 : 0 < 1 / (3 * (m : ℝ) + 8) := by positivity
  have hEpsSmall : 1 / (3 * (m : ℝ) + 8) < 1 / 5 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h := hApprox _ K' hε0 hEpsSmall hK1 hEstimate20 W hΔ hMin2
  have hN := weighted_radical_pos W
  rw [Real.log_mul (by norm_num) hN.ne', exponent_algebra_identity] at h
  have hC : ((faltingsConstant K m : ℕ) : ℝ) = 2 * K' + 8 := by
    simp only [faltingsConstant, hK']
    push_cast
    ring
  rw [hC]
  have hLogSixLe := log_six_lt_two
  have hPowMono3 : log 36 = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hLogSixPos : 0 < log 6 := Real.log_pos (by norm_num)
  have hkReal : 0 ≤ log K' := Real.log_nonneg hK1
  have hkBound2 : log K' ≤ K' - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha0 : 0 ≤ (3 * (m : ℝ) + 8) / (6 * m + 6) := by positivity
  have ha : (3 * (m : ℝ) + 8) / (6 * m + 6) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hDeltaNonneg : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hak : (3 * (m : ℝ) + 8) / (6 * m + 6) * log K' ≤ 4 / 3 * log K' :=
    mul_le_mul_of_nonneg_right ha hkReal
  have hLogBound27 : (1 / 2 + 1 / ((m : ℝ) + 1)) * log 36 ≤ 3 / 2 * log 36 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [hPowMono3]; linarith)
  nlinarith
