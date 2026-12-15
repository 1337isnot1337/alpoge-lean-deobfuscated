/- Reading edition
Shows renaming preserves norms, proves elementary budget inequalities including a
logarithmic bound, and that one signed-digit contraction keeps a rational point close with
controlled height and error growth.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.S.ShiftChainRationalApproximationLift
public import P.ZeroEstimates.L.LocalExpansionTransferLemmas
public import P.Zeta.S.SignedDigitContraction
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.U.UniformRationalPartitionApproximation
public import P.ZeroEstimates.R.RationalBoxSumPrimeApproximation
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_smul_renaming {w : Setup2 L} (g : RenamingGroup) (y : w.W.M.F) : norm2 (g • y) = norm2 y := by
  have h := inner_smul_smul2 g y y
  rw [inner_self, inner_self] at h
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h

theorem budget_product_le {c logBound7 S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (hLNonneg5 : 0 ≤ logBound7) (hL : logBound7 ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * logBound7 ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * logBound7 := mul_nonneg hc0 hLNonneg5
  have h1 : c * logBound7 ≤ S * (2 * S) := mul_le_mul hc hL hLNonneg5 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem log_budget_bounds2 {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hDivInvPowEq : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [hDivInvPowEq, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem exists_rational_contract_close {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (step7 : SignedDigitExpansion) (hTopNormSq2 : norm2 (step7.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (hGammaLe10 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      HasWeightedReductionApproximation w ω y' (fun P => ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) step7 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, hSPowLeG, hGReg, hΛ⟩, hω, hTen⟩ := hreg
  have hHundredLeParam : (100 : ℝ) ≤ w.supportedSet := w.growthBound4.hundred
  have hParamLeS : w.supportedSet ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans hTen
  have hTenPowTwentyLeS : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.supportedSet ^ 10 := pow_le_pow_left₀ (by norm_num) hHundredLeParam 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hParamNonneg : 0 ≤ w.supportedSet := by linarith
  have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.2
  have hOneLeG : 1 ≤ G := (one_le_pow₀ hS1).trans hSPowLeG
  have hCubeLeSeventh : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have hOneLeS7 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have hGLowerS9 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hSSeventhLeNinth : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hSCubeLeNinth : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have hLogTwoGLe : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hLogTwoGNonneg : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : norm2 (step7.top w.W) ≤ S := (pow_le_pow_iff_left₀ (normOf_nonneg _) hS0.le two_ne_zero).1 hTopNormSq2
  have hPartitionNormLeS : norm2 (partitionValue w.W (restrictTo step7.I)) ≤ S := by
    rw [SignedDigitExpansion.decomposition_eq (W := w.W) step7, norm_smul_renaming] at htop
    exact htop
  have hMappedNormLeS : norm2 (indexElement w.W step7.I) ≤ S := by
    rw [(norm_inner_dist_of_box_eq_zero (partition_index_opposite (W := w.W) step7.I)).1]
    exact hPartitionNormLeS
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have hInvSLeInvFour : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have hInvPow14Pos : 0 < S⁻¹ ^ 14 := by positivity
  have hInvPow14LeOne : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have hMulInvPow : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have hInvPow13LeOne : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have hInvTwoGLeInvSPow : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hFourInvSPowLe : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left hInvSLeInvFour (pow_nonneg hu0 12)
    linarith
  obtain ⟨hLogRatioLower, hLogRatioUpper⟩ := log_budget_bounds2 hS1
  have hRhoLogBound : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul hGammaLe10 hLogRatioUpper hLogRatioLower hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have hRhoLogNonneg : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg hRhoNonneg hLogRatioLower
  have hParamMulSuccLeTwoSSq : w.supportedSet * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul hParamLeS (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have hRhoBound8 : (ϱ : ℝ) * (w.supportedSet * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul hGammaLe10 hParamMulSuccLeTwoSSq (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans hSPowLeG
  have hOneLeS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have hThousandSCubeLeFourth : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, ht0Pos, -, ht0Spec⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_near_adapted w (partitionPath_isAdapted (Locality.loc_restrict step7.I)) hS1 hInvPow14Pos hInvPow14LeOne hPartitionNormLeS
  obtain ⟨n0, hn0Pos, -, hn0Spec⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_near_index w step7.I hS1 hInvPow14Pos hInvPow14LeOne hMappedNormLeS
  have ht := (Setup2.IsRat.g w ht0Pos step7.g).smul ϱ
  have hn := (Setup2.IsRat.g w hn0Pos step7.g).smul ϱ
  have hParamLeTwoG : w.supportedSet ≤ 2 * G := by linarith
  have hTwoGPowLeLambda : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeG (by norm_num)
    linarith
  have hHundredLeTwoG : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, hVOneBound, -, hv1Spec⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_box_sum_approx w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) hHundredLeTwoG hParamLeTwoG hInvTwoGLeInvSPow hInvPow13LeOne
    (by linarith) (by linarith) (by linarith) (by linarith) hTwoGPowLeLambda hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have hXOneEstimate := budget_product_le hParamNonneg hParamLeS hLogTwoGNonneg hLogTwoGLe hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, hv2Bound2, -, hv2Spec⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_box_sum_approx w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) hHundredLeTwoG hParamLeTwoG hInvTwoGLeInvSPow hInvPow13LeOne
    (by linarith) (by linarith) (by linarith) (by linarith) hTwoGPowLeLambda hVOneBound hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have hXTwoEstimate := budget_product_le hParamNonneg hParamLeS hLogTwoGNonneg hLogTwoGLe hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, hv2Bound2.mono ?_ ?_, ?_⟩
  · linarith
  · have hSPowSplit : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, hgSpec, hm⟩ := h
    refine ⟨g, hg0, hgSpec, ?_⟩
    have hMostPrimesConj := PrimeWeights2.ForMostGoodPrimes.conj2 ω hm (PrimeWeights2.ForMostGoodPrimes.conj2 ω hv1Spec hv2Spec)
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostPrimesConj (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨hQNonneg, ⟨hQLower, -⟩, ⟨hQBound, -⟩⟩ := hQ
    have hPs : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hP)
    have hMapSmulT : w.reduce2 P (ϱ • (step7.g • t0)) = ϱ • (step7.g • w.reduce2 P t0) := by
      rw [w.reduction_smul3 P ϱ, w.reduceAt_smul_renaming hPs step7.g t0]
    have hrn : w.reduce2 P (ϱ • (step7.g • n0)) = ϱ • (step7.g • w.reduce2 P n0) := by
      rw [w.reduction_smul3 P ϱ, w.reduceAt_smul_renaming hPs step7.g n0]
    have dt : dist (w.reduce2 P (ϱ • (step7.g • t0))) (ϱ • step7.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hMapSmulT, SignedDigitExpansion.decomposition_eq (W := w.A.res P) step7, MetricCone.dist_smul_smul, _root_.dist_smul]
      have := mul_le_mul hGammaLe10 (show dist (w.reduce2 P t0) (partitionValue (w.A.res P) (restrictTo step7.I)) ≤ S⁻¹ ^ 14 from ht0Spec P hPs)
        dist_nonneg hS0.le
      linarith
    have hDistMapSmulNLe : dist (w.reduce2 P (ϱ • (step7.g • n0))) (ϱ • step7.neg2 (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, SignedDigitExpansion.neg2, MetricCone.dist_smul_smul, _root_.dist_smul]
      have := mul_le_mul hGammaLe10 (hn0Spec P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.reduce2 P v2) ((x P ⊞₂ ϱ • step7.top (w.A.res P)) ⊞₂ ϱ • step7.neg2 (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.reduce2 P v2) (w.reduce2 P v1 ⊞₂ w.reduce2 P (ϱ • (step7.g • n0)))
      ((x P ⊞₂ ϱ • step7.top (w.A.res P)) ⊞₂ ϱ • step7.neg2 (w.A.res P))
    have e2 := dist_box_eq_of_compatible (w.reduce2 P v1) (w.reduce2 P (ϱ • (step7.g • n0))) (x P ⊞₂ ϱ • step7.top (w.A.res P))
      (ϱ • step7.neg2 (w.A.res P))
    have hDistVOneTriangle := dist_triangle (w.reduce2 P v1) (w.reduce2 P y ⊞₂ w.reduce2 P (ϱ • (step7.g • t0))) (x P ⊞₂ ϱ • step7.top (w.A.res P))
    have hDistBoxTopEq := dist_box_eq_of_compatible (w.reduce2 P y) (w.reduce2 P (ϱ • (step7.g • t0))) (x P) (ϱ • step7.top (w.A.res P))
    linarith

end ZetaTheory.GridApproximation
