/- Reading edition
Proves exists_scaled_error_bound: given natural numbers blockCount and auxResidueNat and
a real C₁, there are thresholds C₀ and c₀ such that for C ≥ C₀, c ≥ c₀, 100 ≤ Θ,
Θ ^ c ≤ sc.T, 1 ≤ r, ε₁ > 0, o ≥ 0, M ≥ 0 and 0 ≤ a ≤ 1, the quantity
a * (blockCount * (auxResidueNat * r³√ε₁ + lowDigitSum sc 5 + C₁r²o + sc.T^(−9/10)
+ lowDigitSum sc 7) * √M) is at most (Cr³√ε₁ + Cr²o + lowDigitSum sc 9) * √M.
Warning: PrimePowerApproximation.lowDigitSum is not a sum over digits; lowDigitSum sc k
is the single negative power sc.T ^ (-((1 / 3 : ℝ) ^ k)).
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

theorem exists_scaled_error_bound (blockCount auxResidueNat : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : InfiniteDepthScaling) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((blockCount : ℝ) * ((auxResidueNat : ℝ) * (r : ℝ) ^ 3 * √ε₁ + PrimePowerApproximation.lowDigitSum sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        PrimePowerApproximation.lowDigitSum sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9) * √M := by
  refine ⟨(blockCount : ℝ) * auxResidueNat + (blockCount : ℝ) * |C₁|, (3 * blockCount + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 haCond
  have hFirstNatCastNonneg : (0 : ℝ) ≤ blockCount := Nat.cast_nonneg _
  have hSecondNatCastNonneg : (0 : ℝ) ≤ auxResidueNat := Nat.cast_nonneg _
  have hCNonneg : 0 ≤ C := le_trans (by positivity) hC
  have hAffinePowLeT : (((3 * blockCount + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * blockCount + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * blockCount + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hLowDigitSumEq : ∀ k : ℕ, PrimePowerApproximation.lowDigitSum sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hOneLeT h
  have hLowDigitSumFiveLe : PrimePowerApproximation.lowDigitSum sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hLowDigitSumEq]; exact hmono _ _ (by norm_num)
  have hLowDigitSumSevenLe : PrimePowerApproximation.lowDigitSum sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hLowDigitSumEq]; exact hmono _ _ (by norm_num)
  have hNegPowLe : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg hTPos.le _
  have hy : (3 * (blockCount : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have hRpowPowEqTEight : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast hTPos.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (blockCount : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [hRpowPowEqTEight]
      calc (3 * (blockCount : ℝ) + 1) ^ (19683 : ℕ) = (((3 * blockCount + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := hAffinePowLeT
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ hOneLeT (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have hLowDigitSumNineFactor : PrimePowerApproximation.lowDigitSum sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [hLowDigitSumEq, ← Real.rpow_add hTPos]
    congr 1
    norm_num
  have hE : (blockCount : ℝ) * (PrimePowerApproximation.lowDigitSum sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + PrimePowerApproximation.lowDigitSum sc 7) ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    calc (blockCount : ℝ) * (PrimePowerApproximation.lowDigitSum sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + PrimePowerApproximation.lowDigitSum sc 7)
        ≤ (blockCount : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hFirstNatCastNonneg
      _ ≤ (3 * (blockCount : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = PrimePowerApproximation.lowDigitSum sc 9 := hLowDigitSumNineFactor.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (blockCount : ℝ) * auxResidueNat * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (blockCount : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (blockCount : ℝ) * C₁ ≤ C := by
      have : (blockCount : ℝ) * C₁ ≤ (blockCount : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hFirstNatCastNonneg
      have : (0 : ℝ) ≤ (blockCount : ℝ) * auxResidueNat := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have hLowDigitSumNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by rw [hLowDigitSumEq]; exact Real.rpow_nonneg hTPos.le _
  have hY : (blockCount : ℝ) * ((auxResidueNat : ℝ) * (r : ℝ) ^ 3 * √ε₁ + PrimePowerApproximation.lowDigitSum sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + PrimePowerApproximation.lowDigitSum sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg hCNonneg hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg hCNonneg hB
    nlinarith
  have hSqrtMNonneg : 0 ≤ √M := Real.sqrt_nonneg _
  have hYMulSqrtM := mul_le_mul_of_nonneg_right hY hSqrtMNonneg
  have hRMulSqrtMNonneg : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9) * √M := mul_nonneg hR hSqrtMNonneg
  rcases le_or_gt 0 ((blockCount : ℝ) * ((auxResidueNat : ℝ) * (r : ℝ) ^ 3 * √ε₁ + PrimePowerApproximation.lowDigitSum sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + PrimePowerApproximation.lowDigitSum sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h haCond
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end ZetaTheory.DefectVanishesOn.BandUpperComparison
