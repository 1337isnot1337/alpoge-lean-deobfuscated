/- Reading edition
Shows that some constant c exists so that, under growth-scale, prime-size and parameter
hypotheses, an approximation property for a single-layer profile carries over to a
smoothed bump profile rescaled by l, with explicitly enlarged bounds.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransferPart2
public import P.AuxiliaryBounds.B.BoundedSingleLayerProfileConstruction
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

set_option maxHeartbeats 800000 in
theorem singleLayer_tent_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    xVal2 ^ c ≤ S → 100 * xVal2 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ xVal2 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.SizeParams ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) β (fun _ => q₁) (l * xVal2 ^ c₀) (200 / S) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal) β
      (fun _ => q) (l * xVal2 ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := Setup2.exists_bounded_single_layer_profiles L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G xVal2 l η q q₁ _ _ U hreg hcLarge hL hSL hPL hLc hLogLeS hSl hGScale hScaleLower hScaleUpper hη hEtaEstimate hEtaL hl hP hMemAll hFinalCondition
    hq₁ hUMeasurable hUnitNondegenerate hUOneOn h
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hOneLeL : (1 : ℝ) ≤ xVal2 := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have hTenThousandLSqLeS : 10000 * xVal2 ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have hLLeS : xVal2 ≤ S := by nlinarith
  have hLPowLeS : xVal2 ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ hOneLeL (by omega)) hLc
  have hOneLeLPow : (1 : ℝ) ≤ xVal2 ^ c₁ := one_le_pow₀ hOneLeL
  have hTwiceSPowLeLittleL : 2 * S ^ 30 ≤ l := by
    have hTwoLeSPow : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := hSl
  have hQOneCastEq : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have hQMulSPowLeQOne : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [hQOneCastEq]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hPrimeSPowLeQOne : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := hFinalCondition P hP'
    have hSPowBound2 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 hSPowBound2
      _ ≤ q₁ := hQMulSPowLeQOne
  obtain ⟨f, hfm, hfb, hf, hfEstimate⟩ := hc₁ w ω β S G xVal2 l η q₁ U hreg hcLarge hL hSL hPL hLPowLeS hLogLeS hSl hGScale hScaleLower hScaleUpper
    hη hEtaEstimate hEtaL hl hP hPrimeSPowLeQOne hUMeasurable hUnitNondegenerate hUOneOn h
  have hInvEtaLeS : 1 / η ≤ S := hEtaL.trans hLLeS
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLLeS
  have hSizeParams : w.SizeParams ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hScaleUpper, fun P hP' => ?_⟩
    have := hPrimeSPowLeQOne P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hSPowBound2 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hlNonneg : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 hlNonneg
  have hlMulLPowLelMulS : l * xVal2 ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left hLPowLeS hlNonneg
  have hB : l * xVal2 ^ c₁ ≤ G := by nlinarith
  have hB' : l * xVal2 ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have hLLeLSq : xVal2 ≤ xVal2 ^ 2 := by nlinarith
  have hSevenHundredTwoLLeS : 702 * xVal2 ≤ S := by linarith [hTenThousandLSqLeS, hLLeLSq, sq_nonneg xVal2]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hDivSumEq : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have hDivSumLeOne : 700 / S + 2 / S ≤ 1 := by rw [hDivSumEq, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [hDivSumEq]
    have h1 : 1 / η * (702 / S) ≤ xVal2 * (702 / S) := by
      apply mul_le_mul_of_nonneg_right hEtaL; positivity
    have h2 : xVal2 * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := Setup2.has_normalized_tent_of_single_layer (l := l) hreg hη hEtaEstimate hInvEtaLeS hLogPLeS hMemAll hSizeParams hQMulSPowLeQOne hfm hfb hf hB hB' he hDivSumLeOne
    hce hfEstimate
  have hScaledFamilyEq : (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (normalizedTent η (μ / l)).toNNReal := rfl
  rw [hScaledFamilyEq]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ xVal2 ^ 2 := by nlinarith
    have hlMulLPowNonneg : (0 : ℝ) ≤ l * xVal2 ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * xVal2 ^ c₁ := le_trans hTwiceSPowLeLittleL (le_mul_of_one_le_right hlNonneg hOneLeLPow)
    have h2 : l * xVal2 ^ c₁ * 2 ≤ l * xVal2 ^ c₁ * xVal2 ^ 2 := mul_le_mul_of_nonneg_left hL2 hlMulLPowNonneg
    have h3 : l * xVal2 ^ c₁ + 2 * S ^ 30 ≤ l * xVal2 ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * xVal2 ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * xVal2 ^ (c₁ + 2)) := by gcongr
      _ = l * xVal2 ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have hConstAddEtaLe : (702 : ℝ) + η ≤ 900 := by linarith only [hEtaEstimate]
    have hEtaSNonneg : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right hConstAddEtaLe hEtaSNonneg

end ZeroEstimates.Field.Quantitative2
