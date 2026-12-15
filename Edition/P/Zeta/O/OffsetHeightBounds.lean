/- Reading edition
Shows a^k ≤ b^m from a logarithmic comparison and proves uniform height inequalities for
families with exponent offsets, bounding weighted defects and error terms by the constants
of the admissible regime.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.OffsetHeight

open ZeroEstimates

private theorem pow_le_pow_of_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem offset_height_ineq : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ bound12 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    bound12 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x bound12 Θ sc h η σ _ _ e N f D o ε W hx s hD0 hDThetaBound hONonneg hInvTBound hε0 hLeOne hNormY hELogTwo hFiveNLeF hf2 hThetaN hTBound hW
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := s.step.ge
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans s.scale9.hPowLeH
  have hHPos : 0 < h := by linarith
  have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos.le hOneLeH
  have hOneLeLogHT : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := by linarith
  have hStepBound := s.hLogHTLeN
  push_cast at hStepBound
  have hcNonneg : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have hNLower2 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left hOneLeLogHT (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have hnNonneg : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have hLogHTMulLeN : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) hLogHTNonneg]
  have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos hTLeHT
  have hLogTLeTheta : Real.log sc.T ≤ Θ := hLogTLeLogHT.trans s.step.hT
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTwoLower : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hOneLeLogFour : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have hTwoNLeE : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have heLower : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast hTwoNLeE
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right heLower (by linarith)
  have hNLogTwoLower : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hNLower2 (by linarith)
  have hHundredLeELogTwo : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have hScaleLeTheta : bound12 ≤ Θ := s.hScaleBoundLeTheta
  have hEtaPos : 0 < η := s.etaPos
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hCardSigmaLeTheta : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ hOneLeTheta).trans hThetaN
  have hNNonneg : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hTPos _
  have hUPowEqTRpow : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1; ring
  have hTEqUPow : sc.T = u ^ 4000 := by rw [hUPowEqTRpow]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [hUPowEqTRpow, h2]; exact hTBound
  have hSqrtTEq2 : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, hUPowEqTRpow]; congr 1; norm_num
  have hThetaPowLeU : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← hTEqUPow, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact hThetaPowLeT
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have hThetaPowLeUOfLe : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeU
  have hThetaLeU2 : Θ ≤ u := by simpa using hThetaPowLeUOfLe 1 (by norm_num)
  have hHundredLeU : (100 : ℝ) ≤ u := hHundredLeTheta.trans hThetaLeU2
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have huSqLeT : u ^ 2 ≤ sc.T := by rw [hTEqUPow]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have hInvUPos : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) hHundredLeU; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have hOneLeSqrtN : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [hTEqUPow, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact hHundredLeELogTwo
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ hOneLeTheta (by norm_num)).trans hThetaN
  · exact hTBound.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  ·
    intro α
    have hTPowLeFourPowN : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine pow_le_pow_of_log_le hTPos (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left hLogTLeLogHT hcNonneg, mul_nonneg hcNonneg hLogHTNonneg,
        mul_le_mul_of_nonneg_left hOneLeLogFour hnNonneg]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left hTPowLeFourPowN (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (hFiveNLeF α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine pow_le_pow_of_log_le (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left hOneLeLogFour hnNonneg, mul_nonneg hcNonneg hLogHTNonneg]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeTheta) hOneLeSqrtN
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (hThetaPowLeUOfLe 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := huSqLeT
  ·
    have hDLeHU : D ≤ h * u := hDThetaBound.trans (mul_le_mul_of_nonneg_left hThetaLeU2 hHPos.le)
    have hNDLeUPow : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 hDLeHU hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have hUPowFourLe : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have huCubeAddOneLe : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right hHundredLeU (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [hTEqUPow]
    linarith [mul_le_mul_of_nonneg_left huCubeAddOneLe hHPos.le]
  ·
    have hOLeInvUPow : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← hSqrtTEq2, Real.sqrt_eq_rpow, ← Real.rpow_neg hTPos.le]; exact hInvTBound
    have hSqrtNMulOLe : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN hOLeInvUPow hONonneg hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have hInvULeInvThetaPow : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos hThetaPos 10) (hThetaPowLeUOfLe 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one hInvUPos.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one hInvUPos.le (by linarith) (by norm_num)
    have hInvUSqLe : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 hInvUPos.le
    rw [hTi]
    linarith
  · linarith [s.step.scaleEta_pos_le_one]
  ·
    have hSqrtCardLeThetaDiv : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hCardSigmaLeTheta
      have h2 := Real.mul_self_sqrt hThetaPos.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hThetaElevenNonneg : 0 ≤ Θ ^ 11 := by positivity
    have hThetaProdLe : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ hLogTLeTheta hLogTNonneg (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqrtCardLeThetaDiv hs0) hThetaElevenNonneg
    have hHundredThetaCubeLe : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := hHundredLeTheta.trans (le_self_pow₀ hOneLeTheta (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos hThetaPos 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right hHundredThetaCubeLe hs0, mul_nonneg (pow_pos hThetaPos 13).le hs0]
  ·
    have hLogTwoPowF : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have hWeightDiff : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [hLogTwoPowF]
      have hAlphaDiff : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg hHPos.le (mul_nonneg (by positivity) hLogHTNonneg)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => hWeightDiff α
    have hK := mul_le_mul_of_nonneg_left key hNNonneg
    have hCastCardMul : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [hCastCardMul]
    have hScalePos : 0 < bound12 := by linarith [s.hScaleLower5]
    have hEtaLeInvScaleSq : η ≤ (bound12 ^ 2)⁻¹ := by
      have := s.etaLe
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg hScalePos.le, Real.rpow_two] at this
    have hELogTwoNonneg : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have hELogTwoSqLeScaleSq : ((e : ℝ) * Real.log 2) ^ 2 ≤ bound12 ^ 2 := pow_le_pow_left₀ hELogTwoNonneg hELogTwo 2
    have hEtaELogTwoSqLeOne : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (bound12 ^ 2)⁻¹ * bound12 ^ 2 :=
            mul_le_mul hEtaLeInvScaleSq hELogTwoSqLeScaleSq (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hScalePos.ne')
    have hOneLeNSq : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) hNNonneg) hHPos.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLogHTMulLeN hnNonneg) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hEtaELogTwoSqLeOne.trans hn1) hnNonneg) hP0
    have hTenDivELogTwoLeNSq : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right hOneLeNSq hELogTwoNonneg]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left hTenDivELogTwoLeNSq hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) hOneLeNSq
    have hD := mul_le_mul_of_nonneg_left hMN hHPos.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 hnNonneg) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have hTRpowNegNineTenths : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg hTPos.le, inv_pow]; congr 1; rw [hUPowEqTRpow]; congr 1; norm_num
    have hTwoDivTEq : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, hTEqUPow, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have hInvUPowLeInvU : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one hInvUPos.le (by linarith) (by norm_num)
    have hInvUPowMulLe := mul_le_mul_of_nonneg_left (hInvUPowLeInvU.trans hv1) (pow_nonneg hInvUPos.le 3600)
    rw [hTi, hTwoDivTEq, hTRpowNegNineTenths, q]
    linarith [pow_nonneg hInvUPos.le 3600]
  ·
    have hTRpowNegQuarter : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg hTPos.le, inv_pow]; congr 1; rw [hUPowEqTRpow]; congr 1; norm_num
    have hInvThetaLeEta : Θ⁻¹ ≤ η := (inv_le_comm₀ hEtaPos hThetaPos).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one hInvUPos.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos hThetaPos 11) (hThetaPowLeUOfLe 11 (by norm_num)))
    have hThetaPowMulInvEq : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 hThetaPos.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [hTRpowNegQuarter, ← hThetaPowMulInvEq]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end ZetaTheory.SieveParams.Sieve.OffsetHeight
