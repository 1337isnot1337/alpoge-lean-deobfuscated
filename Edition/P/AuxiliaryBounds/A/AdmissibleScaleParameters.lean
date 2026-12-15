/- Reading edition
Given κ ≥ 10, picks constants so that any sufficiently large balanced scale configuration
admits regime parameters h, k, S, G with S³ controlled, admissible moduli, and the
required height inequalities.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

set_option maxHeartbeats 800000 in
theorem exists_admissible_scale_parameters (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → ScalingGridBounds c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        RegimeParams κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ tau2 S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ modulus14 : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ modulus14 → Real.log modulus14 ≤ m * ℓ ^ 2 →
          IsAdmissibleModulus κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) modulus14) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          IsAdmissibleModulus κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L hcPrimeLeM hEllLower2 hn hLoBound hR hLogY hEllLeM hParamCond hη hmPowLeEv htop hT
  obtain ⟨⟨he, hInvBetaLeTau⟩, hK, hExpKEtaLeT, hTPowLeBeta, hlo, hΛ, hfl, hThin, hYAux⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have hHundredLeKappaSq : 100 ≤ κ * κ := by nlinarith
  have hThousandLeKappaCube : 1000 ≤ κ * κ * κ := by nlinarith
  have hcPrimeEq : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have hAffineMulKappaLeCPrime : (40 * κ + 1) * κ ≤ c' := by rw [hcPrimeEq]; nlinarith
  have haAddProductLeCPrime : a + (a + 40 * κ) * κ ≤ c' := by rw [hcPrimeEq, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [hcPrimeEq]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [hcPrimeEq]; nlinarith
  have haAddThreeLeCPrime : a + 3 ≤ c' := by nlinarith
  have hFortyKappaTripleLeCPrime : 40 * κ * 3 ≤ c' := by nlinarith
  have hFortyKappaAddFiveLeCPrime : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have hMillionLeCPrime : 10 ^ 6 ≤ c' := by rw [hcPrimeEq]; nlinarith
  have hFortyKappaSqLeCPrime : 40 * κ * κ ≤ c' := by rw [hcPrimeEq]; nlinarith
  have hFortyKappaAddFourLeA : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have hFortyKappaSqLeA : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans hMillionLeCPrime hcPrimeLeM
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hmLePowCPrime : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have hmLeT : (m : ℝ) ≤ sc.T := hmLePowCPrime.trans hT
  have hmPowLeTPow : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le hmLeT p).trans (pow_le_pow_right₀ hOneLeT hpq)
  have hTPowLeBetaOfLe : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ hOneLeT hp).trans hTPowLeBeta
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hB0 : (0 : ℝ) < B := by linarith
  have hTLeB : sc.T ≤ B := le_mul_of_one_le_left hTPos.le hOneLeBeta
  have hmLeB : (m : ℝ) ≤ B := hmLeT.trans hTLeB
  have hBPowLePowCPrime : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have hSNonempty : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.weightSum3
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hLoLeY : sc.lo ≤ sc.Y := ((sc.bounded2 P₀ hP₀).1).trans (sc.bounded2 P₀ hP₀).2
  have hLoPos : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have hcPrimeLogBLeEll : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans hLoLeY)
      _ ≤ ℓ := hLogY
  have hOneLeLogB : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.hundred_le_T]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have hMillionLeCPrimeReal : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast hMillionLeCPrime
  have hTwoHundredLeEll : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left hOneLeLogB (by positivity : (0 : ℝ) ≤ c')
    linarith
  have hpLogBLeEll : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans hcPrimeLogBLeEll
  set ev := Real.exp ((L : ℝ) * g.η) with homogeneousEvaluation
  have hEvPos : 0 < ev := Real.exp_pos _
  have hmPowLeEv2 : (m : ℝ) ^ c' ≤ ev := hmPowLeEv
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with hVarPos
  have hWdPos : 0 < wd := mul_pos (mul_pos hBetaPos hEvPos) (pow_pos hm0 _)
  have hEvLeExpKEta : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [hVarPos]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 hBetaPos
  have hEvLeT : ev ≤ sc.T := hEvLeExpKEta.trans hExpKEtaLeT
  have hFourMSqWdLeB : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left hExpKEtaLeT hBetaPos.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have hmLeS : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le hmLeB _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul hFourMSqWdLeB hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact hBPowLePowCPrime _ hAffineMulKappaLeCPrime
  have hLogSLeEll : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (hpLogBLeEll (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 hmLeB) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have hLogGLeEll : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact hpLogBLeEll _ (by omega)
  set k := m ^ a with hk
  have hkRealEqPow : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have hNextPowTwoLe : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hSPowKappaLeK : S ^ κ ≤ (k : ℝ) := by
      rw [hkRealEqPow, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 hFortyKappaSqLeA
    have hPrimeCastPos : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le hLoPos (sc.bounded2 P hP).1
    exact
      { growth_scale := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le hmLeB _
              _ = B ^ (2000 * κ) := by ring,
          hLogGLeEll.trans (hEllLeM.trans hmLeS), by
            rw [hG, ← pow_mul]
            exact (hBPowLePowCPrime _ hq3).trans hΛ⟩
        m_ge := hm
        hBaseBound9 := hTwoHundredLeEll
        hEllSqBound := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right hTwoHundredLeEll (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := hParamCond
        hKappaBound10 := hκ
        hMPowLe3 := le_refl _
        hLogBound32 := hLogSLeEll
        hLogLeBound := hLogGLeEll
        hLogPrimeLe2 := fun P hP => (Real.log_le_log (hPrimeCastPos P hP) (sc.bounded2 P hP).2).trans hLogY
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := hThin P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact hmPowLeTPow _ _ hFortyKappaSqLeCPrime
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        hXLo := hXκ.trans (hlo.trans hfl.le)
        hXLeLambda := hXκ.trans hΛ
        hPowFourLe := (pow_le_pow_left₀ (by positivity) hFourMSqWdLeB 4).trans (pow_le_pow_right₀ hB1 (by omega))
        hSPowLeBeta2 := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (hmPowLeTPow _ _ le_rfl) hEvLeT hEvPos.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact hTPowLeBetaOfLe _ hAffineMulKappaLeCPrime
        hSkLe := hSPowKappaLeK
        hMWdLe := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [hkRealEqPow]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 hFortyKappaAddFourLeA
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [hVarPos]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        hKMSqLe := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [hkRealEqPow]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 haAddThreeLeCPrime
            _ ≤ ev := hmPowLeEv2
        hMSqWdLe := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 hFortyKappaAddFiveLeCPrime
              _ ≤ ev := hmPowLeEv2
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [hVarPos]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        hKPowLe := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [hkRealEqPow, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := hmPowLeTPow _ _ le_rfl
            _ ≤ g.β := hTPowLeBetaOfLe _ haAddProductLeCPrime
        hLowerLe := le_refl _
        top_le := htop
        etaLe2 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        hAOne8 := by exact_mod_cast hA1.le
        hCastBound3 := by exact_mod_cast hNextPowTwoLe
        hLBound10 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [homogeneousEvaluation, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := hmLePowCPrime.trans (hmPowLeEv2.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 hFortyKappaTripleLeCPrime
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.tPowInvPos
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      linarith [sc.power_bound, (div_le_one hTPos).mpr hOneLeT, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tLe
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEDivTLeOne (by norm_num)
      _ ≤ sc.e := div_le_self he0.le hOneLeT
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact hmPowLeTPow _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (hmPowLeTPow _ _ (by omega)))
  · intro modulus14 hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have hPLeUpper := (sc.bounded2 P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 hPLeUpper _) hXκ (by positivity)
      (pow_nonneg (by linarith [hLoPos, hLoLeY]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have hPLeUpper := (sc.bounded2 P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul hPLeUpper hXκ (by positivity) (by linarith [hLoPos])

end ZeroEstimates
