/- Reading edition
Finds natural numbers with prescribed logarithm, bounds a sum of error terms by
T^{-(1/3)^9}, rewrites five times a capped minimum, and verifies a coarse profile lies
within bounds.
-/

module
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.M.ModulusChangeStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox.AuxEstimates2

open ZeroEstimates

theorem exists_nat_log_between3 (A : ℝ) (hA : 0 ≤ A) : ∃ Q : ℕ, 0 < Q ∧ A ≤ Real.log Q ∧ Real.log Q ≤ A + 1 := by
  have he : 1 ≤ Real.exp A := Real.one_le_exp hA
  refine ⟨⌈Real.exp A⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by have := Nat.le_ceil (Real.exp A); linarith)]
    exact Nat.le_ceil _
  · have h1 : (⌈Real.exp A⌉₊ : ℝ) ≤ Real.exp A * Real.exp 1 := by
      have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp A)).le
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    rw [Real.log_le_iff_le_exp (by have := Nat.le_ceil (Real.exp A); linarith), Real.exp_add]
    exact h1

theorem error_terms_le_T_pow {T Λ S s : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hs0 : 0 ≤ s)
    (hs : s ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    5 * (Λ * hKBound6 ((T ^ 9)⁻¹) S) + 5 * T ^ (-((1 / 3 : ℝ) ^ 3)) + 10 * (T ^ (-((1 / 3 : ℝ) ^ 3)) * s) +
      2 * ((1 + 5) * T ^ (-((1 / 3 : ℝ) ^ 2)) * s) + 2 * (2 / T * s) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have hTPos : 0 < T := by linarith
  have hThirdCubeExponentEq : T ^ (-((1 / 3 : ℝ) ^ 3)) = T ^ (-(1 / 27 : ℝ)) := by norm_num
  have e2 : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (-(1 / 9 : ℝ)) := by norm_num
  have hThirdNinthExponentEq : T ^ (-((1 / 3 : ℝ) ^ 9)) = T ^ (-(1 / 19683 : ℝ)) := by norm_num
  rw [hThirdCubeExponentEq, e2, hThirdNinthExponentEq]
  have hx0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hNegTwentySeventhPowNonneg : 0 ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hNegNinthLeNegTwentySeventh : T ^ (-(1 / 9 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hinv : 2 / T ≤ 2 * T ^ (-(1 / 27 : ℝ)) := by
    have : T ^ (-1 : ℝ) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at this
    rw [div_eq_mul_inv]
    linarith
  have hInvNinthEqRpow : (T ^ 9)⁻¹ = T ^ (-9 : ℝ) := by
    rw [Real.rpow_neg hTPos.le]
    norm_num
  have hk : hKBound6 ((T ^ 9)⁻¹) S ≤ 2 * T ^ (-3 : ℝ) := by
    unfold hKBound6
    rw [hInvNinthEqRpow]
    have ha : (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul hTPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hb : T ^ (-9 : ℝ) * S ≤ T ^ (-6 : ℝ) := by
      calc T ^ (-9 : ℝ) * S ≤ T ^ (-9 : ℝ) * T ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hTPos.le _)
        _ = T ^ ((-9 : ℝ) + 1 / 1000) := (Real.rpow_add hTPos _ _).symm
        _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)) 2, ← Real.rpow_mul hTPos.le]
      norm_num
    have h2n : 0 ≤ 2 * T ^ (-3 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos.le _)
    calc Real.sqrt (3 * (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-9 : ℝ) * S)
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq h2n
  have hSqrtTermNonneg : 0 ≤ hKBound6 ((T ^ 9)⁻¹) S := Real.sqrt_nonneg _
  have t1 : Λ * hKBound6 ((T ^ 9)⁻¹) S ≤ T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ)) :=
    mul_le_mul hΛ hk hSqrtTermNonneg (Real.rpow_nonneg hTPos.le _)
  have hTwentyMulPowLe : 20 * (T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ))) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) := by
      rw [Real.rpow_add hTPos, Real.rpow_add hTPos]
    have hq : T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hTPos.le _) (Real.rpow_nonneg hTPos.le _)
    nlinarith
  have hSixtyTwoMulPowLe : 62 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) =
        T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) := by
      rw [Real.rpow_add hTPos, Real.rpow_add hTPos]
    have hq : T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_nonneg hNegTwentySeventhPowNonneg hx0
    nlinarith
  have t2 : T ^ (-(1 / 27 : ℝ)) * s ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hs hNegTwentySeventhPowNonneg
  have hSixMulPowMulSLe : (1 + 5) * T ^ (-(1 / 9 : ℝ)) * s ≤ 6 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul hNegNinthLeNegTwentySeventh hs hs0 hNegTwentySeventhPowNonneg
    nlinarith
  have hTwoDivTMulSLe : 2 / T * s ≤ 2 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul hinv hs hs0 (mul_nonneg (by norm_num) hNegTwentySeventhPowNonneg)
    nlinarith
  have hPowLeMulSmallPow : T ^ (-(1 / 27 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := by
    nlinarith
  linarith

end ZetaTheory.Base.RescaledBox.AuxEstimates2

namespace ZetaTheory.Base.RescaledBox.AuxEstimates2

open ZeroEstimates AuxiliaryTheory MetricCone ZetaTheory.DefectVanishesOn ZetaTheory.Base

theorem le_rpow_inv_of_pow_le2 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem five_mul_min_fifth (s : ℝ≥0) : 5 * min s (1 / 5) = min 1 (5 * s) := by
  have h5 : (5 : ℝ≥0) * (1 / 5) = 1 := mul_one_div_cancel (by norm_num)
  rcases le_total s (1 / 5) with hs | hs
  · have : 5 * s ≤ 1 := by
      calc 5 * s ≤ 5 * (1 / 5) := by gcongr
        _ = 1 := h5
    rw [min_eq_left hs, min_eq_right this]
  · have : 1 ≤ 5 * s := by
      calc (1 : ℝ≥0) = 5 * (1 / 5) := h5.symm
        _ ≤ 5 * s := by gcongr
    rw [min_eq_right hs, h5, min_eq_left this]

theorem coarse_profile_within_bounds (kl logTwoSteps m i : ℕ) : (tieredRampWeight kl logTwoSteps m i).withinBounds m (-(kl : ℤ)) logTwoSteps := by
  refine ⟨fun k j j' hJJPrime => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hJKCondition => ?_⟩
  · unfold tieredRampWeight
    dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le | omega | gcongr
  · unfold tieredRampWeight
    split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m - i - j ≤ 5 * m by omega)) zero_le
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  · have h0 : m - i - j = 0 := by omega
    have h1 : ¬ j < m := by omega
    simp [tieredRampWeight, h0, h1]
  · unfold tieredRampWeight at hJKCondition
    split_ifs at hJKCondition
    all_goals first | omega | exact absurd rfl hJKCondition

end ZetaTheory.Base.RescaledBox.AuxEstimates2
