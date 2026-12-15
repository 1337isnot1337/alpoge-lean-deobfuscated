/- Reading edition
Shows the house of a natural number equals itself and produces admissible moduli divisible
by Γ² satisfying size, ratio and logarithmic height bounds.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem house_nat_cast2 (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem exists_admissible_moduli_chain {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.IsAdmissibleModulus4 N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.IsAdmissibleModulus2 N₁ ∧ K.IsAdmissibleModulus2 ρ ∧ K.IsAdmissibleModulus2 (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.supportedSet * ((w.supportedSet * (underlyingPrime p : ℕ)) * (w.supportedSet * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.supportedSet * (underlyingPrime p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, hInvBetaLeTau⟩, -, -, hTPowLeBeta, hBetaLeLo, -, -, -, -⟩, -⟩ := K.hGood14
  have hT := K.T_eq
  have hScaleData := K.cardBound_ge_hundred
  have hScaleYEq : K.scale11.Y = sc.Y := K.scaleAgreement.2.2.1
  have hn : K.scale11.n = sc.n := K.scaleAgreement.2.1
  have hScaleTEq : K.scale11.T = sc.T := K.scaleAgreement.2.2.2.1
  obtain ⟨hNBound, hdvd, hControl, hNCondition⟩ := hN
  rw [hScaleYEq, hn, hScaleTEq] at hControl
  have hScaleLower := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTLeBeta : sc.T ≤ g.β := (le_self_pow₀ hOneLeT (by omega)).trans hTPowLeBeta
  have hCardBoundPowLeBeta : cardBound ^ 30 ≤ g.β := by rw [← hT]; exact hTLeBeta
  have hCardBoundLeT : cardBound ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hBetaPos : 0 < g.β := g.beta_pos
  have hHundredLeBeta : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have hLoLeY : sc.lo ≤ sc.Y := (sc.bounded2 P0 hP0).1.trans (sc.bounded2 P0 hP0).2
  have hTenThousandLeBetaCard : 10000 ≤ g.β * cardBound := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * cardBound := mul_le_mul hHundredLeBeta hScaleData (by norm_num) (by linarith)
    linarith
  have hBetaCardLeBetaT : g.β * cardBound ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hCardBoundLeT hBetaPos.le
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by linarith
  have hBetaCardLeY : g.β * cardBound ≤ sc.Y :=
    hBetaCardLeBetaT.trans ((le_self_pow₀ hOneLeBetaT (by omega)).trans (hBetaLeLo.trans hLoLeY))
  have hOneLeY : 1 ≤ sc.Y := hY
  have hLogYLeT : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    exact (le_mul_of_one_le_left h0 hn1).trans sc.depthBound2
  have hLogBetaCardLeT : Real.log (g.β * cardBound) ≤ sc.T :=
    (Real.log_le_log (by linarith) hBetaCardLeY).trans hLogYLeT
  have hBetaCardCubeLeGamma : (g.β * cardBound) ^ 3 ≤ (K.Γ : ℝ) := K.cube_le_gamma
  have hGammaLeBetaCardFourth : (K.Γ : ℝ) ≤ (g.β * cardBound) ^ 4 := K.gamma_le_fourth
  have hBetaCubeCardCubeLeGamma : g.β ^ 3 * cardBound ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact hBetaCardCubeLeGamma
  have hTenThousandLeGamma : 10000 ≤ (K.Γ : ℝ) :=
    hTenThousandLeBetaCard.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans hBetaCardCubeLeGamma)
  have hGammaRealPos : 0 < (K.Γ : ℝ) := by linarith
  have hGammaPos : 0 < K.Γ := by exact_mod_cast hGammaRealPos
  have hTauBound := sc.eps_pos
  have hOneLeTauBeta : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right hInvBetaLeTau hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at h1
  have hBetaSqCardCubeLeTauGamma : g.β ^ 2 * cardBound ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * cardBound ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * cardBound ^ 3) :=
          le_mul_of_one_le_left (by positivity) hOneLeTauBeta
      _ = sc.τ * (g.β ^ 3 * cardBound ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left hBetaCubeCardCubeLeGamma hTauBound.le
  have hFourLeCardBoundPow : 4 ≤ cardBound ^ 27 := by
    calc (4 : ℝ) ≤ cardBound := by linarith
      _ ≤ cardBound ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have hFourCardCubeLeBeta : 4 * cardBound ^ 3 ≤ g.β := by
    calc 4 * cardBound ^ 3 ≤ cardBound ^ 27 * cardBound ^ 3 := by gcongr
      _ = cardBound ^ 30 := by ring
      _ ≤ g.β := hCardBoundPowLeBeta
  have hBetaLeSq : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hFourCardSixthLeTauGamma : 4 * cardBound ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * cardBound ^ 6 = (4 * cardBound ^ 3) * cardBound ^ 3 := by ring
      _ ≤ g.β * cardBound ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * cardBound ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := hBetaSqCardCubeLeTauGamma
  have hHundredLeBoxBound : 100 ≤ w.supportedSet := w.reduction8.hundred
  have hCardDLeBoxBound : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hBoxBoundLtP : w.supportedSet < (underlyingPrime p : ℝ) := K.threshold_lt_prime
  have hOneLeCardD : 1 ≤ Fintype.card w.D := w.card_slotIndex
  have hP1 : (1 : ℝ) ≤ (underlyingPrime p : ℝ) := by linarith
  have hPLeCardBound : (underlyingPrime p : ℝ) ≤ cardBound := (le_self_pow₀ hP1 (by omega)).trans K.prime_pow_card_le
  have hBoxBoundLeCardBound : w.supportedSet ≤ cardBound := by linarith
  have hCardDLeCardBound : (Fintype.card w.D : ℝ) ≤ cardBound := by linarith
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize hAEq4 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at hControl
  have hA1 : 1 ≤ A := by
    rw [← hAEq4]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeY) (Real.one_le_rpow hOneLeBetaT (Nat.cast_nonneg _))
  have hGammaFourthLeN : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans hControl
  have hOneLeGamma : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have hGammaSqLeFourth : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeGamma (by norm_num)
  have hGammaCubeLeFourth : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeGamma (by norm_num)
  have hTwoLeGammaSq : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ hOneLeGamma (by norm_num)
    linarith
  have hNRealPos : (0 : ℝ) < N := by positivity
  obtain ⟨cubeQuot, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨fourthQuot, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have hCubeDivMod : (K.Γ : ℝ) ^ 3 * cubeQuot + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have hCubeRemLt : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos hGammaPos 3)
  have hFourthDivMod : (K.Γ : ℝ) ^ 4 * fourthQuot + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have hFourthRemLt : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos hGammaPos 4)
  have hCubeRemNonneg : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hFourthRemNonneg : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hOneLeFourthQuot : (1 : ℝ) ≤ fourthQuot := by
    have h1 : (0 : ℝ) < fourthQuot := by
      by_contra h
      have h0 : (fourthQuot : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at hFourthDivMod
      linarith
    have h2 : 0 < fourthQuot := by exact_mod_cast h1
    exact_mod_cast h2
  have hCastGammaSqCubeQuotSucc : ((K.Γ ^ 2 * (cubeQuot + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * fourthQuot : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * fourthQuot := by push_cast; ring
  have hGammaSqCubeQuotSuccPos : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) := by positivity
  have hGammaMulCubeQuotSuccEq : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) = (K.Γ : ℝ) ^ 3 * cubeQuot + (K.Γ : ℝ) ^ 3 := by ring
  have hNLtGammaCubeMulQuotSucc : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) := by
    rw [hGammaMulCubeQuotSuccEq]; linarith
  have hGammaCubeQuotSuccLeNAdd : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [hGammaMulCubeQuotSuccEq]; linarith
  have hGammaCubeLePredMulN : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) hOneLeGamma (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left hGammaFourthLeN (by linarith)
  have hGammaSqCubeQuotSuccLeN : (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ hGammaRealPos
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have hGammaCubeFourthQuotLt : (K.Γ : ℝ) ^ 2 * fourthQuot * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) := by
    refine lt_of_mul_lt_mul_left ?_ hGammaRealPos.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * fourthQuot * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * fourthQuot := by ring
    rw [h1]; linarith
  have hFourthQuotNonneg : (0 : ℝ) ≤ fourthQuot := Nat.cast_nonneg _
  have hGammaSqFourthQuotLeN : (K.Γ : ℝ) ^ 2 * fourthQuot ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right hGammaSqLeFourth hFourthQuotNonneg
    linarith
  have hALeGammaSqFourthQuot : A ≤ (K.Γ : ℝ) ^ 2 * fourthQuot := by
    have h1 : A < fourthQuot + 1 := by
      by_contra h
      have h2 : (fourthQuot : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hGammaRealPos 4).le
      have h4 : ((fourthQuot : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * fourthQuot + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right hTwoLeGammaSq hFourthQuotNonneg
    linarith
  have hALeGammaSqCubeQuotSucc : A ≤ (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) := by
    have hANonneg : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((cubeQuot : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((cubeQuot : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (cubeQuot : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right hANonneg hOneLeGamma
    have h6 : (cubeQuot : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (cubeQuot + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hCastDivGammaSq : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have hGammaSqMulDivEqN : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have hForallMInRange : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.IsAdmissibleModulus2 M := by
    intro M hM hALeM hMN
    unfold PrimePowerSetup.IsAdmissibleModulus2
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [hScaleYEq, hn, hScaleTEq, hAEq4]; exact hALeM
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have hMRealLeN : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr hMRealLeN) hCardDNonneg
        _ ≤ cardBound := hNCondition
  have hNatGammaSqCubeQuotSuccLeN : K.Γ ^ 2 * (cubeQuot + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (cubeQuot + 1) : ℕ) : ℝ) ≤ N := by rw [hCastGammaSqCubeQuotSucc]; exact hGammaSqCubeQuotSuccLeN
    exact_mod_cast h1
  have hNatGammaSqFourthQuotLeN : K.Γ ^ 2 * fourthQuot ≤ N := by
    have h1 : ((K.Γ ^ 2 * fourthQuot : ℕ) : ℝ) ≤ N := by rw [hρr]; exact hGammaSqFourthQuotLeN
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hNBound) hdvd) (pow_pos hGammaPos 2)
  refine ⟨K.Γ ^ 2 * (cubeQuot + 1), K.Γ ^ 2 * fourthQuot, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, hNatGammaSqCubeQuotSuccLeN,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos hGammaPos 2)]; omega
  · refine hForallMInRange _ (Nat.mul_pos (pow_pos hGammaPos 2) (Nat.succ_pos _)) ?_ hNatGammaSqCubeQuotSuccLeN
    rw [hCastGammaSqCubeQuotSucc]; exact hALeGammaSqCubeQuotSucc
  · refine hForallMInRange _ ?_ ?_ hNatGammaSqFourthQuotLeN
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * fourthQuot : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact hALeGammaSqFourthQuot
  · refine hForallMInRange _ hs0 ?_ (Nat.div_le_self _ _)
    rw [hCastDivGammaSq]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hGammaSqLeFourth (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (cubeQuot + 1) : ℕ) : ℝ) := by
      rw [hCastDivGammaSq, hCastGammaSqCubeQuotSucc]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ hGammaRealPos]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * fourthQuot : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (cubeQuot + 1) : ℕ) : ℝ) := by
      rw [hρr, hCastGammaSqCubeQuotSucc]; linarith
    exact_mod_cast h1
  · rw [hCastGammaSqCubeQuotSucc, div_le_iff₀ hNRealPos]
    have hEightCardDLeTauGamma : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have hTwoLeCardFifth : (2 : ℝ) ≤ cardBound ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have hEightCardLeFourCardSixth : 8 * cardBound ≤ 4 * cardBound ^ 6 := by
        have hCardMulTwoLeMulFifth := mul_le_mul_of_nonneg_left hTwoLeCardFifth (by linarith : (0 : ℝ) ≤ cardBound)
        have h12 : cardBound * cardBound ^ 5 = cardBound ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ hGammaRealPos
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hCardDNonneg
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, hCastGammaSqCubeQuotSucc, div_le_iff₀ hGammaSqCubeQuotSuccPos]
    have hnum : (Fintype.card w.D : ℝ) * (w.supportedSet * ((w.supportedSet * (underlyingPrime p : ℕ)) *
        (w.supportedSet * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * fourthQuot)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.supportedSet ^ 3 * (underlyingPrime p : ℕ)) * ((K.Γ : ℝ) ^ 2 * fourthQuot) := by
      ring
    have hCardBoxProductLeSixth : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.supportedSet ^ 3 * (underlyingPrime p : ℕ) ≤ cardBound ^ 6 := by
      have hCardDSqLeCardBoundSq : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ cardBound * cardBound :=
        mul_le_mul hCardDLeCardBound hCardDLeCardBound hCardDNonneg (by linarith)
      have hc3 : w.supportedSet ^ 3 ≤ cardBound ^ 3 := pow_le_pow_left₀ (by linarith) hBoxBoundLeCardBound 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.supportedSet ^ 3 * (underlyingPrime p : ℕ)
          ≤ cardBound * cardBound * cardBound ^ 3 * cardBound :=
            mul_le_mul (mul_le_mul hCardDSqLeCardBoundSq hc3 (by positivity) (by positivity)) hPLeCardBound (by positivity)
              (by positivity)
        _ = cardBound ^ 6 := by ring
    rw [hnum]
    have hGammaSqFourthQuotNonneg : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * fourthQuot := by positivity
    refine le_of_mul_le_mul_left ?_ hGammaRealPos
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.supportedSet ^ 3 * (underlyingPrime p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * fourthQuot))
        ≤ (K.Γ : ℝ) * (cardBound ^ 6 * ((K.Γ : ℝ) ^ 2 * fourthQuot)) := by gcongr
      _ = cardBound ^ 6 * ((K.Γ : ℝ) ^ 2 * fourthQuot * (K.Γ : ℝ)) := by ring
      _ ≤ cardBound ^ 6 * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) := by gcongr
      _ = (4 * cardBound ^ 6) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (cubeQuot + 1))) := by ring
  · rw [house_nat_cast2]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * cardBound) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * cardBound) ^ 4) ^ 3 := pow_le_pow_left₀ hGammaRealPos.le hGammaLeBetaCardFourth 3
        _ = (g.β * cardBound) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * cardBound) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * cardBound) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.supportedSet * (underlyingPrime p : ℕ) ≤ (g.β * cardBound) ^ 2 := by
      have h2 : w.supportedSet * (underlyingPrime p : ℕ) ≤ cardBound * cardBound := mul_le_mul hBoxBoundLeCardBound hPLeCardBound (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (cardBound * cardBound) ≤ (g.β * cardBound) ^ 2 := by
        have h4 : (g.β * cardBound) ^ 2 = (g.β * g.β) * (cardBound * cardBound) := by ring
        rw [h4]
        have h6 : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul hHundredLeBeta hHundredLeBeta (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right h6 (by positivity)
      have h5 : (1 : ℝ) ≤ cardBound * cardBound := by
        have h7 := mul_le_mul hScaleData hScaleData (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.supportedSet * (underlyingPrime p : ℕ)) ≤ Real.log ((g.β * cardBound) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.supportedSet * (underlyingPrime p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * cardBound) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
