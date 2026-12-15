/- Reading edition
Combines rational height and radical comparisons with an invariant power bound to
establish the SL2 image threshold 2¹⁸⁰⁰k¹³ + 1 for coprime integral invariants.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData Real WeierstrassCurve

private lemma eq_intCast_of_coprime_mul {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma globallyMinimal_of_coprime (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : ImportedIsGloballyMinimal W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := eq_intCast_of_coprime_mul (h.pow_right (n := 3)) hΔ.symm hc.symm
  have hkReal : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hChangedDisc : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [hChangedDisc, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hkReal)

private lemma radical_eq_of_coprime {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    curveWeightedRadical W = abcRadical W.Δ.natAbs := by
  unfold curveWeightedRadical weightedRadical abcRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have hpDvdDelta : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' hpDvdDelta hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma jInv_baseChange_rat (W : WeierstrassCurve ℤ) :
    jInv2 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv2, baseChange, map_c₄, map_Δ]

private lemma log_six_le_three_log_two : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma log_invariant_power_threshold {k : ℕ} (hk : 1 ≤ k) :
    log (invariantPowerThreshold k : ℝ) = 1800 * log 2 + 13 * log k := by
  have hkReal : (k : ℝ) ≠ 0 := by positivity
  rw [invariantPowerThreshold, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem large_image_of_invariant_power_bound : LargeImageFromInvariantPowerBound := by
  intro hP hR k hk hG W p hΔ hcop hN hp hComboSwap13
  by_contra hPowLe
  have hDeltaRatNeZero : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have hUpperEstimate := hR ℚ (W.baseChange ℚ) p hDeltaRatNeZero hp (by omega) hPowLe
  obtain ⟨hMemRadical, hHeight⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← jInv_baseChange_rat] at hMemRadical hHeight
  rw [← radical_eq_of_coprime hcop] at hMemRadical
  have hSizeAux5 := hG W hΔ (globallyMinimal_of_coprime W hcop)
  set N := curveWeightedRadical W
  set j := jInv2 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hkBound5 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have hSeventh : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast hComboSwap13
    linarith
  have hMPos : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ hSizeAux5
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have hLogM2 := log_le_log hMPos hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at hLogM2
  have hPowMono3 : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have hExp : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [hExp, hPowMono3] at hLogM2
  have h6 := log_six_le_three_log_two
  have hScaleSixty : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have hkReal : 0 ≤ log (k : ℝ) := log_nonneg hkBound5
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [baseHeightConstant, Nat.cast_ofNat] at hUpperEstimate
    linarith [mul_le_mul_of_nonneg_right hSeventh hj0]
  have hlt : (invariantPowerThreshold k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold invariantPowerThreshold; positivity)) hlt
  rw [log_invariant_power_threshold hk] at this
  exact this.not_ge hB

end ArithmeticResults.EllipticArithmetic
