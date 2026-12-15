/- Reading edition
Defines a rounded auxiliary scale and local error terms, then derives inverse-power bounds
for combined errors under explicit growth and prime proximity hypotheses.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates
public import P.ZeroEstimates.S.ShortPrimeIntervalErrorEstimates
public import P.ZeroEstimates.P.ParameterRangeInequalities
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def branchBoxWidth (Y : ℕ) (S : ℝ) : ℕ := ⌊w.rootScale Y * S⁻¹ ^ 200⌋₊

def branchResidueError (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * LocalEstimates10.totalLocalDefect P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.supportedSet ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def branchEntropyError (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * hKBound6 (w.branchResidueError S P n Y N') (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N') + 2)

def branchBoundaryError (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.supportedSet * S⁻¹ ^ 300 * w.rootScale Y / w.branchBoxWidth Y S

set_option maxHeartbeats 800000 in
theorem branch_box_error_bounds {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.supportedSet ^ 10 ≤ S)
    (hc1 : 100 ≤ w.supportedSet) (hOneLeD12 : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (hPLeYAddH : Y < P)
    (hPUpper2 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N')) + 1 ≤ S) ∧
    (1 ≤ w.branchBoxWidth Y S ∧ k ≤ w.branchBoxWidth Y S ∧ 2 * w.branchBoxWidth Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y ∧ (2 * w.supportedSet ^ 3 * w.branchBoxWidth Y S) ^ Fintype.card w.D < P ∧ 2 * w.supportedSet * w.rootScale Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ LocalEstimates10.totalLocalDefect P n N' ∧ LocalEstimates10.totalLocalDefect P n N' ≤ 1 / 8 ∧
      LocalEstimates10.totalLocalDefect P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.branchResidueError S P n Y N' ∧ w.branchResidueError S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.branchEntropyError S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (LocalEstimates10.entropyErrorScale S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.branchEntropyError S P n Y N' + LocalEstimates10.inverseSumScale S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.branchBoundaryError Y S ∧ w.branchBoundaryError Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.branchBoundaryError Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.branchBoxWidth Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.branchBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have hFloorEq : w.branchBoxWidth Y S = ⌊w.rootScale Y * S⁻¹ ^ 200⌋₊ := rfl
  have hDefectExpansion : w.branchResidueError S P n Y N' = 4 * LocalEstimates10.totalLocalDefect P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.supportedSet ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.branchEntropyError S P n Y N' = 2 * Real.sqrt (3 * w.branchResidueError S P n Y N' ^ ((3 : ℝ) / 4) +
      w.branchResidueError S P n Y N' * (2 * Real.log ((Y : ℝ) * w.cosetFiberSize Y N') + 2)) := rfl
  have hScaleRatioEq : w.branchBoundaryError Y S = (Fintype.card w.D : ℝ) * w.supportedSet * S⁻¹ ^ 300 * w.rootScale Y / w.branchBoxWidth Y S := rfl
  have hPowerQuotientEq : w.cosetFiberSize Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have hRootEqRpow : w.rootScale Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold Setup2.rootScale; rw [one_div]
  generalize w.branchEntropyError S P n Y N' = η at *
  generalize w.branchBoundaryError Y S = ζ at *
  generalize w.branchResidueError S P n Y N' = τ at *
  generalize w.branchBoxWidth Y S = H at *
  generalize w.cosetFiberSize Y N' = M at *
  generalize w.rootScale Y = r at *
  generalize w.supportedSet = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hOneLeDReal : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD12
  have hdNeZero : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have hSLePowThreeHundred : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hOneLeK : (1 : ℝ) ≤ k := by linarith
  have hOneLeT : 1 ≤ t := by linarith
  have hOneLeKT : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeT
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ hOneLeKT (by omega)).trans hY
  have hInvSPowLe : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have hPLeYMulSum : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    hPUpper2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hOneLeY : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hOneLeKT) hY'
  have hOneLeYNPrime : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have hLogYNPrimeNonneg : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg hOneLeYNPrime
  have hLogYNPrimeLeHalfS : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left hLogYNPrimeNonneg hOneLeDReal) hlq
  obtain ⟨⟨hBoundedPredsDefinable, hExistsScalarsFormula, hDeltaLe, fourCoordinateTensor, hJacobianCertDefinable, hBoundedEquivDefinable, -⟩, -, ⟨hEstimate, hSegmentBound, -, hTSuccBound⟩, ⟨hScaleLower, hScaleEstimate, hEtaAux, hScaleAux, hScaleControl, -, -⟩,
    ⟨hLogLower7, -, hLogAux8, hLogControl⟩, -, -⟩ := LocalEstimates10.short_interval_parameter_bounds hS ht' hk' hY' hPLeYAddH hPLeYMulSum hq hLogYNPrimeLeHalfS
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at hInvSPowLe hPLeYMulSum hScaleControl hLogLower7 hLogAux8 hLogControl hFloorEq hDefectExpansion hScaleRatioEq ⊢
  have hSMulUEqOne : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, hSMulUEqOne, one_pow, one_mul]
  have hSMulUPowSucc : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hUPowAntitone : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hUPowLeOne : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have hPowAddDecay : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have hcLeS : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hdLeS : (d : ℝ) ≤ S := hd.trans hcLeS
  obtain ⟨⟨hScaledNLeKZeroMulTwoPowT, hAMulNOneLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize, hFirstBound, hFirstSizeLeTwoPowT⟩, hOneLeH, hkPowLeTwoH, hRelation, hr0, hSPowLeY⟩ :=
    ParameterChoices.parameter_size_bounds2 hS hu hc hc1 hOneLeD12 ht hk hY hPLeYAddH hRootEqRpow hFloorEq
  have hYPos : (0 : ℝ) < Y := by linarith
  have hSPowMulUPowEqOne : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have hKFourthPowCancel : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, hSPowMulUPowEqOne, mul_one]
  have hTwoHBoundMulUPow := mul_le_mul_of_nonneg_right hkPowLeTwoH (pow_nonneg hu0.le 800)
  have hYLtP : (Y : ℝ) < P := by exact_mod_cast hPLeYAddH
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [hUPowLeOne 300]) hYPos.le
    linarith
  have hOneLeTwoY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hYNPrimePos : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' hYPos
  have hTwoYLeScaledYFifth : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ hOneLeY (show 5 ≠ 0 by norm_num); linarith
  have hOneLeScaledYFifth : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have hOneLeTwoYPow : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ hOneLeTwoY
  have hPPowLeTwoYPow : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hNPrimePos : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) hOneLeTwoYPow) hN; linarith
  have hOneLeYMulUPow : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right hSPowLeY (pow_nonneg hu0.le 1000)
    linarith
  have hLocalDefectLeUPow : LocalEstimates10.totalLocalDefect P n N' ≤ u ^ 1000 := by
    unfold LocalEstimates10.totalLocalDefect
    rw [div_le_iff₀ hNPrimePos]
    have e2 := mul_le_mul hTwoYLeScaledYFifth hPPowLeTwoYPow (by positivity) (by positivity)
    have hExpEqPow2 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) hOneLeYMulUPow
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have hPPowDivYNPrimeLeUPow : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ hYNPrimePos]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul hPPowLeTwoYPow (by linarith) (by positivity) (by positivity)
    have hMulBound30 := mul_le_mul_of_nonneg_left hOneLeYMulUPow hNPrimePos.le
    linarith
  have hYMLeYNPrimePow : Y * M ≤ (Y * N') ^ d := by rw [hPowerQuotientEq]; exact Nat.mul_div_le _ _
  have hLogYMLeHalfS : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast hYMLeYNPrimePow
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨hEtaLower, hEtaUpper, hη⟩ := ParameterChoices.perturbation_param_bounds hS hu hc hc1 hd hEtaAux hLocalDefectLeUPow (by positivity) hPPowDivYNPrimeLeUPow hLogYMLeHalfS hDefectExpansion eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have hSKErrorBound : LocalEstimates10.inverseSumScale S k ≤ 20 * u ^ 298 := by
    unfold LocalEstimates10.inverseSumScale
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have hZetaNonneg : 0 ≤ ζ := by
    rw [hScaleRatioEq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [hScaleRatioEq, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul hdLeS hcLeS hc0 hS0.le
    have hdcMulUPowLe : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul hdcMulUPowLe hRelation (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have hExpEqPow2 := hUPowAntitone 31 98 (by norm_num)
    have hMulBound30 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hPowAddDecay 30 1
    have hPowEq17 : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have hkCubeDivHLe : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have hExpEqPow2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeK (by norm_num)
    linarith
  have hSqrtErrorBound : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := hUPowAntitone 31 300 (by norm_num)
      have e2 := hUPowAntitone 31 800 (by norm_num)
      have hExpEqPow2 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hPowAddDecay 30 1
      have hMulBound30 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have hExpEqPow2 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := hPowAddDecay 16 10
    have hMulBound30 := pow_pos hu0 16
    have hPowEq17 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [hPowEq17]
    linarith
  have hkSuccScaledBound : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have hkMulSuccDivHLe : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have hExpEqPow2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeK (by norm_num)
      have hMulBound30 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hOneLeK (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right hkMulSuccDivHLe (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := hUPowAntitone 10 798 (by norm_num)
    have hExpEqPow2 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := hPowAddDecay 8 2
    have hMulBound30 := pow_pos hu0 8
    linarith
  refine ⟨⟨hBoundedPredsDefinable, hExistsScalarsFormula, hDeltaLe, fourCoordinateTensor, hJacobianCertDefinable, hBoundedEquivDefinable, ?_⟩, ⟨hScaledNLeKZeroMulTwoPowT, hAMulNOneLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize, hFirstBound, hFirstSizeLeTwoPowT, hInvSPowLe⟩, ⟨hEstimate, hSegmentBound, hTSuccBound⟩,
    ⟨hScaleLower, hScaleEstimate, hEtaAux, hScaleAux, hScaleControl, hEtaLower, hEtaUpper, ?_⟩, ⟨hLogLower7, ?_, hLogAux8, hLogControl⟩, ⟨hZetaNonneg, hζ⟩, hSqrtErrorBound, hkSuccScaledBound⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := hPowAddDecay 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := hUPowAntitone 61 73 (by norm_num)
    have e2 := hUPowAntitone 61 298 (by norm_num)
    have hExpEqPow2 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := hPowAddDecay 60 1
    have hPowEq17 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have huPowPos := pow_pos hu0 60
    rw [hPowEq17]
    linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
