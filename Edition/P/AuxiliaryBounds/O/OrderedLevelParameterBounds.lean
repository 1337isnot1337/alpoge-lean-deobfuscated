/- Reading edition
Verifies a bundle of explicit numeric inequalities for error, growth and size parameters
when the new threshold is the thirtieth power of a large base threshold.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.LevelParameters
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ordered_level_parameter_bounds {T T₂ e₁ e₂ G₁ G₂ supportedSet : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (hEUpper2 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (hOneLeScale12 : supportedSet ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * supportedSet * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ supportedSet ≤ T₂ := by
  have hOneLeT : (1:ℝ) ≤ T := by linarith
  have hOneLeTTwo : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ hOneLeT
  have hTTwoPos : (0:ℝ) < T₂ := by linarith
  have hTPowTwentyThreeLeTTwo : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTFifthLeTPowTwentyThree : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTSqLeTPowTwentyThree : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTFourthLeTPowTwentyThree : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTenThousandLeTSq : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have hTenThousandLeTTwo : (10000:ℝ) ≤ T₂ := by linarith
  have hNCastNonneg : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hDCastNonneg : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hNLeTTwo : (N:ℝ) ≤ T₂ := hN.trans (hTFifthLeTPowTwentyThree.trans hTPowTwentyThreeLeTTwo)
  have hETwoNonneg : 0 ≤ e₂ := by rw [he₂]; positivity
  have hEOneNonneg : 0 ≤ e₁ := by rw [he₁]; positivity
  have hTTwoTenthPos : (0:ℝ) < T₂ ^ 10 := by positivity
  have hEOneEqETwoMulInv : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have hTTwoSqLeTTwoTenth : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ hOneLeTTwo (by norm_num)
  have hScaledNLeTTwoTenth : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) hNLeTTwo hNCastNonneg hTTwoPos.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one hTTwoTenthPos).2 hScaledNLeTTwoTenth
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [hEOneEqETwoMulInv]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h hETwoNonneg
      _ = e₂ := one_mul _
  have hETwoLeHundredth : e₂ ≤ 1 / 100 := hEUpper2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg hNCastNonneg hEOneNonneg
  have hScaledNEOneLeETwo : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have hCSqLeT : supportedSet ^ 2 ≤ T := by
    rcases le_total (supportedSet ^ 2) 1 with h | h
    · linarith
    · calc supportedSet ^ 2 ≤ (supportedSet ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = supportedSet ^ 10 := by ring
        _ ≤ T := hOneLeScale12
  have hNFourthLeTFifthFourth : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ hNCastNonneg hN 4
  have hScaledCSqNFourthLeTTwo : 2500 * supportedSet ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * supportedSet ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) hCSqLeT (sq_nonneg _) (by positivity)
    have h2 : 2500 * supportedSet ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 hNFourthLeTFifthFourth (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have hDSqLeTSq : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hDCastNonneg hd 2
  have hThousandDSqLeTTwoCube : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) hDSqLeTSq (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ hOneLeTTwo (by norm_num)
    linarith
  have hEOneLeInvTTwoTenth : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ hTTwoTenthPos (pow_le_pow_right₀ hOneLeTTwo (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * supportedSet * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * supportedSet ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right hScaledCSqNFourthLeTTwo (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeTTwo)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul hThousandDSqLeTTwoCube hEOneLeInvTTwoTenth hEOneNonneg (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total supportedSet 1 with h | h
    · linarith
    · nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.LevelParameters
