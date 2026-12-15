/- Reading edition
Shows that the c-scaled pullback of the stacked weighted family satisfies a transfer
certificate with radius G^4, height G^20 and error 1/T, under size and logarithmic modulus
hypotheses.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.W.WittInputsFromVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem scaled_stack_transfer_cert {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    TransferCertificate.HasUniformPathApproximation (StructuralData.smul c (pushNodeFamily Q' v ρ₀ (weightedStackFamily ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have hBounds := hScaled8
  obtain ⟨hFirstBound, -, -⟩ := hBounds
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with hGEq2
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hNEq3
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hkNonneg : 0 ≤ k := Real.rpow_nonneg hTPos.le _
  have hTEqKPowThousand : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTRootEqKPowTen : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTenPowFiveLeK : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) hFirstBound (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear hFirstBound
  have hOneLeK : 1 ≤ k := le_trans (by norm_num) hTenPowFiveLeK
  have hTLeG : sc.T ≤ G := sc.threshold_le_half
  have hK20LeT : k ^ 20 ≤ sc.T := by rw [hTEqKPowThousand]; exact pow_le_pow_right₀ hOneLeK (by norm_num)
  have hKPowTwentyLeG : k ^ 20 ≤ G := hK20LeT.trans hTLeG
  have hK10LeG : k ^ 10 ≤ G := (pow_le_pow_right₀ hOneLeK (by norm_num)).trans hKPowTwentyLeG
  have hKLeG : k ≤ G := (le_self_pow₀ hOneLeK (by norm_num)).trans hKPowTwentyLeG
  have hOneLeG : 1 ≤ G := hOneLeK.trans hKLeG
  have hGPos : 0 < G := by linarith
  have hTenPowHundredLeG : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) hTenPowFiveLeK 20
    rw [← pow_mul] at this
    exact this.trans hKPowTwentyLeG
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hRhoZeroNonneg : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hCLeK : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := ZetaTheory.WittInputTransfer.transfer_witt_inputs_of_weights hScaled8 ρ₀ hrk J hnm
  rw [hTRootEqKPowTen] at hY
  obtain ⟨ω, hω⟩ := ZetaTheory.WittInputTransfer.exists_weighting_large_level ((G ^ 18) ^ 140)
  have hGPowerBounds : ApproxRegime (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { hHundredLe7 := by linarith [le_self_pow₀ hOneLeG (by norm_num : (18 : ℕ) ≠ 0)]
      hBase3 := by  linarith
      hScaleLe10 := pow_le_pow_right₀ hOneLeG (by norm_num)
      hPowMulLe2 := by  rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeG (by norm_num)
      lo_le2 := le_rfl
      hInvLeOne := (div_le_one (by positivity)).2 (one_le_pow₀ hOneLeG)
      output := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => hLogBound28 α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, hNEq3]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm hkNonneg
      _ = k ^ 2 := by ring
  have hLogGLeG : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hGPos]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left hKLeG (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have hLogG18Le : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have hLogG18Nonneg : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ hOneLeG)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hkNonneg) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le hOneLeK (one_le_pow₀ hOneLeG))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have hKSqGLeKTenG : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeK (by norm_num)) hGPos.le
  have hKLeKTenG : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ hOneLeK (by norm_num : (10 : ℕ) ≠ 0)) hOneLeG zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have hScaledKTenGLeGSq : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hkNonneg 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ hOneLeK (by norm_num)).trans hKPowTwentyLeG
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) hGPos.le
      _ = G ^ 2 := by ring
  have hThreeKLeG : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) hkNonneg
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ hOneLeK (by norm_num)).trans hKPowTwentyLeG
    linarith
  have hRAddTwoLeG : (r : ℝ) + 2 ≤ G := by linarith
  have hRLogProductLe : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hRAddTwoLeG (by positivity)) hLogG18Le hLogG18Nonneg (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right hK10LeG (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ hOneLeG (by norm_num)
  have hConstantLeGFourth : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ hOneLeG (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right hConstantLeGFourth (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := wittInputs_pushed (q' := Q') hGPowerBounds v ρ₀ (hrk.trans (hKLeG.trans hGLeSq)) (σ := k) hOneLeK (hKLeG.trans hGLeSq) hH
    (hR1.trans hScaledKTenGLeGSq) hD hY
  have hCLeGSq : (c : ℝ) ≤ G ^ 2 := hCLeK.trans (hKLeG.trans hGLeSq)
  have hM := smul_compatibility hGPowerBounds c hCLeGSq (hR1.trans hScaledKTenGLeGSq) hD hE
  refine pathApprox_mono hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right hCLeK (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ hOneLeK (by norm_num)).trans hKPowTwentyLeG
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 hGPos.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hOneLeG)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (hCLeK.trans hKLeG) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left hLogG18Le (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ hOneLeG (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hInvGSqLeU : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTPos.le hTLeG 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw hInvGSqLeU (by positivity) (by linarith)
      have hTwoULeTwoKU : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right hCLeK (by positivity))
    have hNineKSqLeT : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [hTEqKPowThousand]; exact pow_le_pow_right₀ hOneLeK (by norm_num))
    have hNineKSqULeInvT : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right hNineKSqLeT hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have hULeKSqU : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ hOneLeK)
    linarith

end ZetaTheory.GradedFlag.Approximation15
