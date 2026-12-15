/- Reading edition
Shows under the band approximant hypothesis that a local product expansion can be repeated
N times, scaling the parameters roughly by N, √N and adding η to the error.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.R.RepeatedStackValuationTransfer
public import P.Zeta.Z.ZetaStackComparisons
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

set_option maxHeartbeats 800000 in
theorem product_expansion_repeat (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ bound12) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    HasLocalProductExpansion w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (HasLocalProductExpansion w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, hCmSpec⟩ := WeightedStepFiberCompatibility.exists_repeated_stack_transfer
  obtain ⟨ceOne, C₁, hCeOneSpec, -, Hn⟩ := unselected_le_sqrt hH
  obtain ⟨ceTwo, C₂, hCeTwoSpec⟩ := exists_good_modulus_top_window hH
  obtain ⟨ceThree, hCeThreeSpec⟩ := admissibleDefect_scale_consequences (cm + 200)
  refine ⟨max ceOne (max ceTwo ceThree), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hC1⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, exists_sup_bound⟩ := hCeTwoSpec ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hC3⟩ := hCeThreeSpec ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS hRBound hRCond hD0 hDEstimate hONonneg hOBound hmn hf hε0 hEpsLeOne hP hPCond hThetaN hTBound
    hLogSqrt2 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have hCTwoLeMax : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hCmAddLeMax : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have hFirstConstLeMax : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have hSecondConstLeMax : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have hCmOffsetLeMax : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := admissibleDefect.mono hx hc1 hFirstConstLeMax le_rfl hS
  have hFirst := admissibleDefect.mono hx hCTwoLeMax hSecondConstLeMax le_rfl hS
  have hFinite := admissibleDefect.mono hx hc3 hCmOffsetLeMax le_rfl hS
  obtain ⟨errorExponent, he, -, -, -, env, rat, hSumLe, hThetaLeT, hTLeH⟩ := hC3 hx hFinite
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTLeScale : Real.log sc.T ≤ bound12 := env.log_square_le_of_size
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.step.ge
  have hHundredLeScale : (100 : ℝ) ≤ bound12 := hS.hScaleLower5
  have hScaleLeTheta : bound12 ≤ Θ := hS.hScaleBoundLeTheta
  have hCardSigmaLeTheta : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.hNBound5
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hTRpowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hRpowLe : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hThetaLeT.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hThetaPowLeT : Θ ^ (cm + 200) ≤ sc.T := hV.trans hTRpowLeT
  have hThetaSixLe : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hThetaSqLe : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hTwoThetaLeSq : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hTenPowThetaLeSix : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 5
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hCmThetaLePow : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hOneLeTheta (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ hOneLeTheta hCmAddLeMax
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have hScaleLogLeThetaPow : ((cm : ℝ) + 100) * bound12 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left hScaleLeTheta (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, hSupSpec⟩ := exists_sup_bound (w := w) (U := ((cm : ℝ) + 100) * bound12 + 30 * Real.log sc.T) hx hFirst hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLogTwoPowLower : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast hPCond α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ bound12 := fun α => by rw [hlq]; exact hf α
  have hLogTwoPowLeTheta : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans hScaleLeTheta
  have hCardScaleLeThetaSq : (Fintype.card σ : ℝ) * bound12 ≤ Θ ^ 2 := by
    have := mul_le_mul hCardSigmaLeTheta hScaleLeTheta (by linarith) (by linarith)
    linarith
  have hCardScaleLeTRpow : (Fintype.card σ : ℝ) * bound12 ≤ sc.T ^ (1 / 1000 : ℝ) := hCardScaleLeThetaSq.trans (hThetaSqLe.trans hV)
  have hTLeSq : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hOneLeT hTPos.le
    linarith
  have hTenPowThetaLeT : (10 : ℝ) ^ 10 * Θ ≤ sc.T := hTenPowThetaLeSix.trans (hThetaSixLe.trans hThetaPowLeT)
  have hHPos : 0 < h := lt_of_lt_of_le (pow_pos hTPos _) hTLeH
  have hDLeScaledH : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (hTenPowThetaLeT.trans hTLeSq) hHPos.le
    have := mul_le_mul_of_nonneg_right hDEstimate (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hNLeT : (N : ℝ) ≤ sc.T := hTBound.trans hRpowLe
  have hNDLeScaledH : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul hNLeT hDEstimate hD0 hTPos.le
    have h2 := mul_le_mul_of_nonneg_left hTenPowThetaLeT (mul_nonneg hTPos.le hHPos.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hCmScaleNonneg : 0 ≤ (cm : ℝ) * bound12 := by positivity
  have hCmLogTLe := mul_le_mul_of_nonneg_left hLogTLeScale (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have hnLogYLeScaleBound : (sc.n : ℝ) * Real.log sc.Y ≤ bound12 := hS.hSymm
  have hRSqLe : R ^ 2 ≤ N := (pow_le_pow_left₀ hRBound hRCond 2).trans hThetaN
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have hOneLeSqrtSum : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have hTwoPowEstimate := hC1 (q := fun α => 2 ^ f α) hx hSn hmn hP hLogTwoPowLeTheta hONonneg hOBound hε0 s
  have hELeInvTPow : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  obtain ⟨s', -, -⟩ := hCmSpec (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := MatrixExpBound.topScaleIndex η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * bound12) (zc := 5 * sc.n * Real.log 2) (z := bound12)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (deltaR := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) errorExponent hELeInvTPow sup hP hLogTwoPowLower
    hqz (by linarith) hCardScaleLeTRpow rat (by linarith) (hCardScaleLeTRpow.trans hTRpowLeT) hDLeScaledH
    (fun α => by have := hqz α; linarith) (by linarith) hSupSpec (by linarith) (by exact_mod_cast hN1) hNLeT
    hNDLeScaledH hRSqLe hOneLeSqrtSum (by exact_mod_cast hσ1) s hTwoPowEstimate
  have hLogHTSqLe : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) hTPos.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have h6 : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ hOneLeT (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTFiveMulTEq : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have hOLeOne : o ≤ 1 := hOBound.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have hTwoLeN3 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have hSqrtNSq : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have hOneLeSqrtN : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have hLogTLeSqrtN : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt hLogSqrt2)
    have hSqrtCardNonneg : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have hSqrtNNonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hEpsMulSqrtLe := mul_le_mul_of_nonneg_right hEpsLeOne hSqrtCardNonneg
    have hSqrtSumAddOneLe : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have hMulFirstBound := mul_le_mul_of_nonneg_left hLogTLeSqrtN ha0
    have hMulSecondBound := mul_le_mul_of_nonneg_left hOneLeSqrtN ha0
    have hSqrtLogProductLeN : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right hSqrtSumAddOneLe hLogTNonneg
    have h2 := mul_le_mul_of_nonneg_left hSqrtLogProductLeN hSqrtCardNonneg
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) hSqrtNNonneg
    have h4 := mul_le_mul_of_nonneg_left h2 hSqrtNNonneg
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith
  have hε' : ε + WeightedStepFiberCompatibility.o₁ sc ≤ ε + η := by
    have hFiveLeNine : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have h0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by unfold PrimePowerApproximation.lowDigitSum; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ hOneLeTheta
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold WeightedStepFiberCompatibility.o₁
    linarith
  obtain ⟨s'', -⟩ := HasLocalProductExpansion.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end ZetaTheory.SieveParams.Sieve
