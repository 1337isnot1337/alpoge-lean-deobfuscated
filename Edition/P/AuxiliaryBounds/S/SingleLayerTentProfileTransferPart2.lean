/- Reading edition
Defines an asymmetric tent function and transfers a single-layer approximation hypothesis
at an enlarged modulus to its rescaled profile with explicit radius and error bounds.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.T.TwoProfileWeightedSupportSplit
public import P.AuxiliaryBounds.N.NormalizedAsymmetricTentWeight
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling
public import P.AuxiliaryBounds.S.SingleLayerBumpApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def asymmetricTent (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem singleLayer_tent_transfer (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    SizeParams ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal)
      (fun _ => q) (l * L ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := Setup2.exists_bounded_single_layer_profiles c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω S G L l η q q₁ _ _ U hreg hL hSL hPL hLc hLogLeS hSl hGScale hScaleLower hScaleUpper hη hEtaAux hEtaL hl hP hMemAll hQCondition hq₁
    hUMeasurable hUnitNondegenerate hUOneOn h
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hOneLeL : (1 : ℝ) ≤ L := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have hTenThousandLSqLeS : 10000 * L ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have hLLeS : L ≤ S := by nlinarith
  have hLPowLeS : L ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ hOneLeL (by omega)) hLc
  have hOneLeLPow : (1 : ℝ) ≤ L ^ c₁ := one_le_pow₀ hOneLeL
  have hSLeLittleL : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hSl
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
    have h1 := hQCondition P hP'
    have hSPowBound2 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 hSPowBound2
      _ ≤ q₁ := hQMulSPowLeQOne
  obtain ⟨f, hfm, hfb, hf, hfSpec⟩ := hc₁ w ω S G L l η q₁ U hreg hL hSL hPL hLPowLeS hLogLeS hSl hGScale hScaleLower hScaleUpper hη hEtaAux
    hEtaL hl hP hPrimeSPowLeQOne hUMeasurable hUnitNondegenerate hUOneOn h
  have hInvEtaLeS : 1 / η ≤ S := hEtaL.trans hLLeS
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLLeS
  have hSizeParamsQOne : SizeParams ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hScaleUpper, fun P hP' => ?_⟩
    have := hPrimeSPowLeQOne P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hSPowBound2 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hLittleLSqLeG : l ^ 2 ≤ G := hGScale
  have hLittleLNonneg : (0 : ℝ) ≤ l := by linarith
  have hLittleLMulLPowLe : l * L ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left hLPowLeS hLittleLNonneg
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 hLittleLNonneg
  have hB : l * L ^ c₁ ≤ G := by nlinarith
  have hB' : l * L ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have hLLeLSq : L ≤ L ^ 2 := by nlinarith
  have hScaledLLeS : 702 * L ≤ S := by linarith [hTenThousandLSqLeS, hLLeLSq, sq_nonneg L]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hDivSumEq : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have hDivSumLeOne : 700 / S + 2 / S ≤ 1 := by rw [hDivSumEq, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [hDivSumEq]
    have h1 : 1 / η * (702 / S) ≤ L * (702 / S) := by
      apply mul_le_mul_of_nonneg_right hEtaL; positivity
    have h2 : L * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := Setup2.has_normalized_tent_of_single_layer (l := l) hreg hη hEtaAux hInvEtaLeS hLogPLeS hMemAll hSizeParamsQOne hQMulSPowLeQOne hfm hfb hf hB hB' he hDivSumLeOne hce
    hfSpec
  have hScaledFamilyEq : (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (asymmetricTent η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (normalizedTent η (μ / l)).toNNReal := rfl
  rw [hScaledFamilyEq]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
    have hLittleLMulLPowNonneg : (0 : ℝ) ≤ l * L ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * L ^ c₁ := le_trans hTwiceSPowLeLittleL (le_mul_of_one_le_right hLittleLNonneg hOneLeLPow)
    have h2 : l * L ^ c₁ * 2 ≤ l * L ^ c₁ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hLittleLMulLPowNonneg
    have h3 : l * L ^ c₁ + 2 * S ^ 30 ≤ l * L ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * L ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * L ^ (c₁ + 2)) := by gcongr
      _ = l * L ^ (c₁ + 2) / η := by ring
  · have hEtaPos : 0 < η := hη
    have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end ZeroEstimates
