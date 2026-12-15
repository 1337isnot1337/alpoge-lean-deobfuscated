/- Reading edition
Combining several key estimates, bounds a logarithmically weighted prime sum of
differences of a quartic kernel integral by a multiple of the scale parameter plus a
decaying error.
-/

module
public import P.AuxiliaryBounds.L.LogarithmicLengthBound
public import P.AuxiliaryBounds.M.MainBandEstimateAssembly
public import P.AuxiliaryBounds.B.BandApproximantExistence
public import P.AuxiliaryBounds.P.PrimeWeightedTowerRectangleEstimate
public import P.AuxiliaryBounds.D.DepthProfileAndPrimeLogSums
public import P.ZeroEstimates.W.WeightedDepthAndPrimeErrorAssembly

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory DepthProfileBounds2

set_option maxHeartbeats 800000 in
theorem prime_kernel_sum_bound (hW : Nonempty Setup2) (hH : BandApproximantExists) (hAux26 : InductiveDepthStep) (hC : CombinedHeightEstimate)
    (hR : PerturbationDistanceBound) :
    ∃ c c' growthExponent3 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : CoupledDepthScaling c c' growthExponent3 cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (quarticKernelIntegral ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            quarticKernelIntegral (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, hcPrime⟩ := hAux26
  obtain ⟨growthExponent3, hineq⟩ := exists_main_band_estimate hH hC hR
  obtain ⟨cH, hcH⟩ := exists_vanishing_weights_wide hH
  refine ⟨c, c', growthExponent3, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, params, iA, hTauFixTwo, F, kappa, hkReal, hkle, hKappaLo, hKappaLeHiMulEll, hBounded, hHLocal, h1, h0, hiAux, hFAux, hF, hFa, hFAdditional,
    hFLeT2, hsum, hn, hControl10⟩ := hcPrime w m P.ℓ P.sc P.sc₁ P.g P.L P.hCPrimeLeM P.hTwoLeEll P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.bound_spec P.hScaleValid P.hLogYLeEll P.hEllLeM3 P.hEllPowLeM2 P.etaLe2 P.hParameterBound7 P.hBetaEtaBound P.hTPowBound5
  clear hcPrime
  have hTwoLeM : (2 : ℝ) ≤ m := P.hTwoLeEll.trans P.hEllLeM3
  have hm0 : (0 : ℝ) < m := by linarith only [hTwoLeM]
  have hβ := P.g.beta_pos
  have hη := P.g.eta_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have hTwoLeQ : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have hOneLeQ : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have hQPowMono : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ hOneLeQ h
  have hQPowLeExpT : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.hKLogQLeT2
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with hBetaDef
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with hVrPos
  have hTwoLeVr : 2 ≤ vr := P.hTwoLeExpLEta
  set j₀ := β * vr with hGridLowerBound
  set wd := j₀ * (m : ℝ) ^ c with hVariance
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have hWdPos : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨primePowPred, hgq⟩ : ∃ primePowPred : ℕ → ℕ, ∀ n, primePowPred n + 1 = (P.q₀ : ℕ) ^ (n + P.auxExponent + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.auxExponent + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have hQPowNeZero : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have hWideScaleParams : GridSizeBounds cH P.sc₁ P.g P.T' := by
    have h := P.hValidScale7; unfold GridSizeBounds at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hExistsJA : ∀ α, Nonempty (w.VanishingWeights P.sc₁ (primePowPred (params α).n + 1) (P.g.bandIndicatorProfile (iA α) (hTauFixTwo α))) := by
    intro α
    have hb := hBounded α
    rw [← P.g.intervalRect_toBoundedStep hb.2.2.2.2.2]
    refine hcH w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.hTBound6) (by rw [P.e₁]; exact P.hInvTPrimeLeE) hWideScaleParams
      (by rw [P.G₁]; exact P.hBetaTPrimePowLeG) (by rw [P.τ₁]; exact P.hTauUpper3) (by rw [P.τ₁]; exact P.hInvBetaLeTau2) _ _
      (RectangleRepresentation.toBoundedStep_isBounded _ (fun i => ?_)) (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) ?_ ?_
    · rw [P.n₁]; unfold ExtendedGridPoint.intervalRect; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.hModulusLower.trans (hQPowMono _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (hQPowMono _ _ (by have := P.hExponentSumLeK; omega)).trans hQPowLeExpT
  have hJB : ∀ α, Nonempty (w.VanishingWeights P.sc ((P.q₀ : ℕ) ^ P.k) ((params α).truncatedDifferenceProfile (iA α))) := by
    intro α
    have hb := hBounded α
    rw [← (params α).towerRect_toBoundedStep (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine hcH w P.sc P.g P.T' P.hTBound6 P.hInvTPrimeLeE P.hValidScale7 P.hBetaTPrimePowLeG P.hTauUpper3 P.hInvBetaLeTau2 _ _
      (RectangleRepresentation.toBoundedStep_isBounded _ (fun i => ?_)) (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) ?_ ?_
    · rw [P.n_eq]; unfold TowerConstants2.towerRect TowerConstants2.tensorPowBinomTerm; dsimp only
      have := (params α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstants2.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.hProductLeModulus2
    · push_cast; exact hQPowLeExpT
  have stepA := fun α => (hExistsJA α).some
  have JB := fun α => (hJB α).some
  have hPredAddOneReal : ∀ α, (↑(primePowPred (params α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((params α).n + P.auxExponent + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨hLogTwoLower, hLogTwoUpper⟩ := hControl10 ((P.q₀ : ℕ) ^ P.k) primePowPred (by push_cast; exact P.hProductLeModulus)
    (by push_cast; rw [Real.log_pow]; exact P.hLogModulusLeMEllSq)
    (fun α => by
      have hb := hBounded α
      obtain ⟨hA1, hA2⟩ := P.hFamilyLowerBounds (params α).n hb.2.2.1
      refine ⟨by rw [hPredAddOneReal]; exact hA1, ?_, by rw [hPredAddOneReal]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.hExponentSumLeK; omega)) stepA JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.hBetaEtaBound
  have htA : ∀ α, hTauFixTwo α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (hTauFixTwo α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := hHLocal α
    linarith only [h2, h3, h4, htop, ha0]
  have hExpKEtaLeVrSq : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [hVrPos, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.K_le_two_L
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have hFourJLeA : 4 * j₀ ≤ a := by
    have hFourLeMSq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hTwoLeM]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [hFourLeMSq, hOneLeMPow]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, hVariance]; ring
  have hD : ∀ α, DepthProfileBounds (r α) ((params α).n) (F α) (params α).depthProfile m c M j₀ vr a (vr * j₀) := fun α =>
    { hHalfLeR := (hBounded α).1
      r_le := (hBounded α).2.1
      hFNonneg := fun μ h => (hF α μ h).1
      hFLeM2 := fun μ h => (hF α μ h).2.trans (min_le_left _ _)
      hMulFLe := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (hF α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      hFAlmostAntitone := hFa α
      hMulFMonotone := fun μ hμ μ' hμ' h => hFAdditional α μ μ' hμ h
      hFMeasurable := hFAux α
      hTAntitone := antitone_depthProfile _
      htNonneg := fun μ => (depthProfile_nonneg_le _ μ).1
      hTLeN2 := fun μ => (depthProfile_nonneg_le _ μ).2
      htZeroAbove := fun μ h => depthProfile_eq_zero_of_large _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left hExpKEtaLeVrSq hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [hGridLowerBound]; ring
        linarith only [e1, e2, h])
      hFLeT := fun μ h => hFLeT2 α μ h.1 h.2
      hJZeroPos := by positivity
      hJZeroLeRA := by
        have e1 := mul_le_mul_of_nonneg_right (hBounded α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, hFourJLeA]
      hParameterBound7 := by linarith only [hTwoLeVr]
      top_le := le_rfl }
  have hHundredLeT : 100 ≤ T := P.sc.hundred_le_T
  have hOneLeVrMSqSq : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [hTwoLeVr, hTwoLeM]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.hExpMSqPowLeT
  have hPrimeRealPos : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have hPrimeIntervalBounds : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, hsDef⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have hDepthBounds : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depth_nonneg_and_le_min (hD α) (div_pos (mul_pos (by linarith [(hBounded α).1]) ha0) (hPrimeRealPos Q))
  have hCMLeBetaT : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [hsDef]; split_ifs with h
    · exact Or.inr ⟨h, ((hDepthBounds α Q).2.trans (min_le_right _ _)).trans hCMLeBetaT⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [hsDef]; split_ifs
    exacts [(hDepthBounds α Q).1, le_rfl]
  have hsLeTwoMAOverQ : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [hsDef]; split_ifs
    · have h := (hDepthBounds α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (hBounded α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (hPrimeRealPos Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (hPrimeRealPos Q).le
  have hLogQNonneg : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg hOneLeQ
  have hlg : ∀ α, Real.log (↑(primePowPred (params α).n) + 1) =
      (((params α).n + P.auxExponent + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, hPredAddOneReal]
  have hLogPredSuccLeKLogQ : ∀ α, Real.log (↑(primePowPred (params α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ hLogQNonneg
    exact_mod_cast (by have := (hBounded α).2.2.1; have := P.hExponentSumLeK; omega)
  have hLogPredSuccNonneg : ∀ α, 0 ≤ Real.log (↑(primePowPred (params α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have hWeightedLogSumLe : ∑ α, r α * a * Real.log (↑(primePowPred (params α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le) (hLogPredSuccLeKLogQ α) (hLogPredSuccNonneg α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCombinedBound : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.hDepthExpressionBound
  have hEllPos : 0 < ℓ := by linarith [P.hTwoLeEll]
  have hMPos : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have hAMulEllPowNonneg : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(primePowPred (params α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle hAMulEllPowNonneg
    linarith only [e1, e2, hWeightedLogSumLe, hCombinedBound, hX1]
  have hKMMEllPowLeG : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have hExpEqPow2 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, hExpEqPow2, hCombinedBound]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.hGrowthScaleValid P.q₀ P.hLogQBound5 (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.hTPowBound5) P.L params iA hTauFixTwo P.K_le_two_L P.hExpLEtaBound
    (fun α => (hBounded α).2.2.2) h1 h0 (fun α => (hBounded α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (params α).n + P.auxExponent) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (hBounded α).2.2.1; have := P.hExponentSumLeK; omega) P.hBetaTPowLeQPowB
    (fun α => P.hYBetaTPowLeQPowAux.trans (hQPowMono _ _ (Nat.le_add_left _ _))) le_rfl P.hKLogQLeT2
    (fun α => primePowPred (params α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.hProductLeQPowK)
    stepA JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ hLogTwoLower hLogTwoUpper (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.hMPowLeBeta) hDA hKMMEllPowLeG (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hTwoLeM])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (hPrimeIntervalBounds Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 hsLeTwoMAOverQ
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (hPrimeRealPos Q).le)
  have hKappaNonneg : 0 ≤ kappa := le_trans (by positivity) hKappaLo
  have hKappaJDivWdLeOne : kappa * j₀ / wd ≤ 1 := by
    rw [div_le_one hWdPos, hVariance]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [hTwoLeM]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have hExpEqPow2 := mul_le_mul_of_nonneg_right (hKappaLeHiMulEll.trans e1) e2.le
    linarith only [hExpEqPow2]
  have hS := prime_weighted_tower_rect_estimate params iA hTauFixTwo P.K_le_two_L (fun α => (hBounded α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (kappa := kappa) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl hHLocal hWdPos hm0 rfl hKappaNonneg hKappaJDivWdLeOne (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have hPrimeLower := (hPrimeIntervalBounds Q hQ).1
      have hCMulMPos : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le; linarith only [e1]) (by positivity) hPrimeLower
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (hiAux α).1)
    (div_nonneg hβ.le (by linarith only [hHundredLeT])) s
    (fun α Q _ => by
      rw [hsDef]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have hRAMulEqBetaExp : ∀ α, r α * a = P.g.β * Real.exp ((hTauFixTwo α : ℝ) * P.g.η) := hHLocal
  simp only [← hRAMulEqBetaExp] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [hTwoLeVr, hTwoLeM]
  have hVrMSqLeSquare : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, hTwoLeM]
  have hMLeT : (m : ℝ) ≤ T := hvm.trans (hVrMSqLeSquare.trans hZT)
  have hVrLeT : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [hTwoLeVr]) (by nlinarith only [hTwoLeM])
    linarith only [this, hVrMSqLeSquare, hZT]
  have hLogTLe : Real.log T ≤ ℓ := P.hLogTLeEll
  have hLEtaLe : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) hVrLeT).trans hLogTLe
  have hLogSqLe : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans hLogTLe
  obtain ⟨hS0, hS1⟩ := sum_log_primes_le2 ⌈8 * (c : ℝ) * m⌉₊ hOneLeVrMSqSq
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.hLogQLeLEtaAdd
  have hThreeDivLe : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hTwoLeM
  have hDA := weighted_depth_log_sum_le (r := r) (nn := fun α => ((params α).n : ℝ)) (a := a) (kappa := kappa) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (logScale2 := P.L * P.g.η) (m := m) (nb := ((P.auxExponent + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(hBounded α).1], (hBounded α).2.1⟩) P.hTwoLeEll hLogQNonneg hlq
    (by linarith only [hlq, hLEtaLe, hThreeDivLe, P.hTwoLeEll]) P.hExponentLogQLeEllPow hn hKappaNonneg
  have hSumLe : ∑ α, r α * a * Real.log (↑(primePowPred (params α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * kappa * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have hEtaMulLeOne : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.hEtaLeInvM hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have hKEtaLe : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.K_le_two_L
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, hLEtaLe]
  have hFourLogMLe : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [hTwoLeVr])
      nlinarith only [this, hTwoLeM]
    have := (Real.log_le_log (by positivity) h).trans hLogSqLe
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [hFourLogMLe, P.hTwoLeEll]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have hBetaLeJ : β ≤ j₀ := by rw [hGridLowerBound]; nlinarith only [hTwoLeVr, hβ]
  exact prime_sum_le_log_scale_add_error hc hkReal P.hTwoLeEll P.hEllLeM3 hKappaLo ha0 hβ (by linarith only [hBetaLeJ, hFourJLeA, hβ]) hMLeT
    (fun α => ⟨(hBounded α).1, (hBounded α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (hBounded α).2.2.1⟩)
    (fun α => ⟨by positivity, ((hiAux α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, hsLeTwoMAOverQ α Q⟩) hη.le hEtaMulLeOne (by positivity) hKEtaLe P.hLogModulusLeMEllSq
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [hLogSqLe])) hSumLe
    (le_of_eq (by rw [← hmM]; ring)) key
    (sum_prime_kernel_diff_le (by positivity) (by linarith only [hTwoLeM]) (by positivity)) hY

end ZeroEstimates
