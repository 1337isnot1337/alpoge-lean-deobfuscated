/- Reading edition
States and proves that two explicit small error terms are bounded by a constant multiple
of the digit sum times the square root of the wide index set size.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.SmallErrorBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def smallErrorClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {S' : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (GridParameters Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (scaledHeight2 h * shiftedLevelCount β r) + 2 * ZeroEstimates.hKBound6 (Fintype.card (GridParameters Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r))

theorem small_error_bound : smallErrorClaim := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc S' hSBound hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  set T := sc.T with hTEq4
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hTPos : 0 < T := by linarith
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hMNonneg : 0 ≤ M := by linarith
  have hMLeT : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hTLeH : T ≤ h := by simpa using hR.env.threshold_le_half
  have ha : 2 / (scaledHeight2 h * shiftedLevelCount β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (shiftedLevelCount β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ scaledHeight2 h * shiftedLevelCount β r := by
        unfold scaledHeight2
        nlinarith [mul_nonneg (le_trans hTPos.le hTLeH) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) hTPos hle
  have hScaledNonneg : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg hMNonneg (Real.rpow_nonneg hTPos.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hMLeT (Real.rpow_nonneg hTPos.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add hTPos]; norm_num
  have hPowLe : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hScaledNonneg hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul hTPos.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hMLeT (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)) (Real.rpow_nonneg hTPos.le _)
            (Real.rpow_nonneg hTPos.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add hTPos]; norm_num
  have hProdLe : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg hTPos.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add hTPos]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul hTPos.le]; norm_num
  have hk : ZeroEstimates.hKBound6 (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold ZeroEstimates.hKBound6
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 8 := le_trans (Real.rpow_nonneg hTPos.le _) he
  have hOneLeSqrtM : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have hTwoDivT : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (scaledHeight2 h * shiftedLevelCount β r) + 2 * ZeroEstimates.hKBound6 (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * PrimePowerApproximation.lowDigitSum sc 8 := by rw [hTwoDivT]; nlinarith
    _ = 6 * PrimePowerApproximation.lowDigitSum sc 8 * 1 := by ring
    _ ≤ 6 * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left hOneLeSqrtM (by positivity)

end ZetaTheory.SieveParams.SmallErrorBound
