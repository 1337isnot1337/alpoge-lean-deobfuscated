/- Reading edition
Combines the individual parameter hypotheses on thresholds, weights, ratios and counts
into a single explicit bound showing the accumulated error stays below a small negative
power.
-/

module

public import P.Zeta.D.DyadicLowHighSplittingEquivalence

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateSplitting3

open ZeroEstimates

set_option maxHeartbeats 800000 in
theorem combined_error_bound {T Θ θ I R P S ν C : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hThetaPowLe8 : Θ ^ 3000 ≤ T)
    (hThetaNonneg13 : 0 ≤ θ) (hθ : θ ≤ 5 * Θ) (hI0 : 0 ≤ I) (hI : I ≤ 2 * Θ ^ 2) (hSizePos2 : 0 ≤ R)
    (hP : 4 * R * T ^ 20 ≤ P) (hP0 : 0 < P) (hS0 : 0 ≤ S) (hS : S ≤ I * T ^ (1 / 1000 : ℝ))
    (hNuNonneg5 : 0 ≤ ν) (hν : ν * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) / 2) (hCNonneg : 0 ≤ C) (hC : C ≤ Θ) :
    I ≤ T ^ (1 / 1000 : ℝ) ∧ 0 ≤ I * R / P ∧ I * R / P ≤ 1 ∧
      θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) + θ * 8 * hKBound6 (I * R / P) S +
          2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) := by
  have hSixteenLeT : (16 : ℝ) ≤ T := by
    refine le_trans ?_ hT
    calc (16 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  clear hT
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = I * R / P := ⟨_, rfl⟩
  rw [← hu] at hS hν ⊢
  rw [← hτ]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hTPos.le _
  have hQNonneg : 0 ≤ Q := hQ ▸ Real.rpow_nonneg hTPos.le _
  have hUPowThousandEqT : u ^ 1000 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le,
      show (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hQFourthEqT : Q ^ 4 = T := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hTwoLeQ : 2 ≤ Q := by
    have hTwoFourthLeQFourth : (2 : ℝ) ^ 4 ≤ Q ^ 4 := by
      rw [hQFourthEqT]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hQNonneg (by norm_num)).1 hTwoFourthLeQFourth
  have hOneLeQ : 1 ≤ Q := by linarith
  have hQPos : 0 < Q := by linarith
  have hThetaCubeLeU : Θ ^ 3 ≤ u := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hThetaNonneg 3) hu0 (n := 1000) (by norm_num)).1 ?_
    calc (Θ ^ 3) ^ 1000 = Θ ^ 3000 := by ring
      _ ≤ T := hThetaPowLe8
      _ = u ^ 1000 := hUPowThousandEqT.symm
  have hULeQ : u ≤ Q := by
    refine (pow_le_pow_iff_left₀ hu0 hQNonneg (n := 1000) (by norm_num)).1 ?_
    rw [hUPowThousandEqT, ← hQFourthEqT]
    exact pow_le_pow_right₀ hOneLeQ (by norm_num)
  have hu3 : u ^ 3 ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hu0 3) (pow_nonneg hQNonneg 2) (n := 1000) (by norm_num)).1 ?_
    calc (u ^ 3) ^ 1000 = (u ^ 1000) ^ 3 := by ring
      _ = Q ^ 12 := by rw [hUPowThousandEqT, ← hQFourthEqT]; ring
      _ ≤ Q ^ 2000 := pow_le_pow_right₀ hOneLeQ (by norm_num)
      _ = (Q ^ 2) ^ 1000 := by ring
  have hILe : I ≤ Θ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg Θ) (show (0 : ℝ) ≤ Θ - 2 by linarith)]
  have hILeU : I ≤ u := hILe.trans hThetaCubeLeU
  have hIQ : I ≤ Q := hILeU.trans hULeQ
  have hTauNonneg : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg hI0 hSizePos2) hP0.le
  have hTauMulFourTPowLeI : τ * (4 * T ^ 20) ≤ I := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hI0]
  have hW : 4 * (τ * Q ^ 79) ≤ 1 := by
    have h1 : Q * (4 * (τ * Q ^ 79)) ≤ Q * 1 := by
      have e : τ * (4 * T ^ 20) = Q * (4 * (τ * Q ^ 79)) := by rw [← hQFourthEqT]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hQPos
  have hTauMulQPowNonneg : 0 ≤ τ * Q ^ 79 := mul_nonneg hTauNonneg (pow_nonneg hQNonneg 79)
  have hTauLeTauMulQPow : τ ≤ τ * Q ^ 79 := le_mul_of_one_le_right hTauNonneg (one_le_pow₀ hOneLeQ)
  have hSLeQSq : S ≤ Q ^ 2 := by
    have : I * u ≤ Q * Q := mul_le_mul hIQ hULeQ hu0 hQNonneg
    nlinarith
  have hTauSMulQFourthLeOne : τ * S * Q ^ 4 ≤ 1 := by
    have h1 : τ * S * Q ^ 4 ≤ τ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSLeQSq hTauNonneg) (pow_nonneg hQNonneg 4)
    have h2 : τ * Q ^ 2 * Q ^ 4 ≤ τ * Q ^ 79 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeQ (by norm_num)) hTauNonneg
    linarith
  have ha0 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hTauNonneg _
  have ha4 : (τ ^ ((3 : ℝ) / 4)) ^ 4 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTauNonneg,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hTauRpowMulQFourthLeOne : τ ^ ((3 : ℝ) / 4) * Q ^ 4 ≤ 1 := by
    have h : (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 ≤ 1 ^ 4 := by
      calc (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 = τ ^ 3 * Q ^ 16 := by rw [mul_pow, ha4]; ring
        _ ≤ τ ^ 3 * Q ^ 237 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeQ (by norm_num)) (pow_nonneg hTauNonneg 3)
        _ = (τ * Q ^ 79) ^ 3 := by ring
        _ ≤ 1 := pow_le_one₀ hTauMulQPowNonneg (by linarith)
        _ = 1 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 (pow_nonneg hQNonneg 4)) zero_le_one (by norm_num)).1 h
  have hk : hKBound6 τ S ≤ 1 / Q := by
    have hx : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2 ≤ 1 := by
      have h4 : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 ≤ 4 := by
        have e : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4
            = 3 * (τ ^ ((3 : ℝ) / 4) * Q ^ 4) + τ * S * Q ^ 4 := by ring
        linarith
      have hFourLeQSq : 4 ≤ Q ^ 2 := by nlinarith
      have h5 : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2) ≤ Q ^ 2 * 1 := by
        have e : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2)
            = (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 := by ring
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    unfold hKBound6
    calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ Real.sqrt ((1 / Q) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
          exact hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hNuLe6 : ν ≤ u := by nlinarith [mul_le_mul_of_nonneg_left hHalfLtLogTwo.le hNuNonneg5]
  have hCLeU : C ≤ u := by
    have : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneLeTheta (by norm_num)
    linarith
  have h3 : Real.sqrt (I * (C * ν / T)) ≤ 1 / Q := by
    have hICNu : I * C * ν ≤ Q ^ 2 := by
      have h1 : I * C * ν ≤ u * u * u :=
        mul_le_mul (mul_le_mul hILeU hCLeU hCNonneg hu0) hNuLe6 hNuNonneg5 (mul_nonneg hu0 hu0)
      have e : u * u * u = u ^ 3 := by ring
      linarith
    have hx : I * (C * ν / T) ≤ (1 / Q) ^ 2 := by
      rw [div_pow, one_pow, ← hQFourthEqT, show I * (C * ν / Q ^ 4) = (I * C * ν) / Q ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc I * C * ν * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right hICNu (sq_nonneg Q)
        _ = 1 * Q ^ 4 := by ring
    calc Real.sqrt (I * (C * ν / T)) ≤ Real.sqrt ((1 / Q) ^ 2) := Real.sqrt_le_sqrt hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have hSqrtILeTwoTheta : Real.sqrt I ≤ 2 * Θ := by
    calc Real.sqrt I ≤ Real.sqrt ((2 * Θ) ^ 2) := Real.sqrt_le_sqrt (by
          have e : (2 * Θ) ^ 2 = 4 * Θ ^ 2 := by ring
          have := sq_nonneg Θ
          linarith)
      _ = 2 * Θ := Real.sqrt_sq (by linarith)
  have hTNegQuarterEqInvQ : T ^ (-(1 / 4 : ℝ)) = 1 / Q := by rw [hQ, Real.rpow_neg hTPos.le, inv_eq_one_div]
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ 1 / Q := by
    rw [← hTNegQuarterEqInvQ]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvQLeTNegRpow : 1 / Q ≤ T ^ (-(1 / 81 : ℝ)) := by
    rw [← hTNegQuarterEqInvQ]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have he0 : 0 ≤ 1 / Q := by positivity
  refine ⟨hILeU, hTauNonneg, by linarith, ?_⟩
  have hThetaScaledSqrtIBound : θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) ≤ (5 * Θ) * (1 / Q * (2 * Θ)) :=
    mul_le_mul hθ (mul_le_mul h13 hSqrtILeTwoTheta (Real.sqrt_nonneg _) he0)
      (mul_nonneg (Real.rpow_nonneg hTPos.le _) (Real.sqrt_nonneg _)) (by linarith)
  have hThetaEightTermBound : θ * 8 * hKBound6 τ S ≤ (5 * Θ) * 8 * (1 / Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ (by norm_num)) hk (Real.sqrt_nonneg _) (by linarith)
  have hTwiceThetaSqrtBound : 2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ 2 * ((5 * Θ) * (1 / Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ h3 (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have hThetaPolyLeThetaTenth : 10 * Θ ^ 2 + 50 * Θ ≤ Θ ^ 10 := by
    have hThetaLeSq : Θ ≤ Θ ^ 2 := by
      calc Θ = Θ * 1 := (mul_one Θ).symm
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hOneLeTheta hThetaNonneg
        _ = Θ ^ 2 := (sq Θ).symm
    have hSixtyLeThetaEighth : (60 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta (by norm_num))
    have h1 : 60 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right hSixtyLeThetaEighth (sq_nonneg Θ)
    have e : Θ ^ 10 = Θ ^ 8 * Θ ^ 2 := by ring
    linarith only [h1, e, hThetaLeSq]
  have hfin : (10 * Θ ^ 2 + 50 * Θ) * (1 / Q) ≤ Θ ^ 10 * (1 / Q) := mul_le_mul_of_nonneg_right hThetaPolyLeThetaTenth he0
  have hlast : Θ ^ 10 * (1 / Q) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) :=
    mul_le_mul_of_nonneg_left hInvQLeTNegRpow (pow_nonneg hThetaNonneg 10)
  linarith only [hThetaScaledSqrtIBound, hThetaEightTermBound, hTwiceThetaSqrtBound, hfin, hlast]

end ZetaTheory.Filter.CoordinateSplitting3
