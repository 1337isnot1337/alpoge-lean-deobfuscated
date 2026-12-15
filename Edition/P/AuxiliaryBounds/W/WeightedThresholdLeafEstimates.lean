/- Reading edition
Establishes parameter inequalities for threshold blocks and derives quantitative
approximation bounds for left leaf profiles formed from normalized weighted threshold
sums.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.D.DecreasingProfileClosureFacts
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.AuxiliaryBounds.L.LayeredProfileSlicingApprox
public import P.ZeroEstimates.W.WeightedIterateProfileBounds
public import P.ZeroEstimates.Q.QuadraticBarrierIterateContraction
public import P.AuxiliaryBounds.T.ThresholdIterationProfiles
public import P.AuxiliaryBounds.W.WeightedThresholdSumBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace WeightedThresholdLeaves
open ZeroEstimates.RectangleRepresentation


theorem has_weighted_threshold_left_leaves {w : Setup2} {ω : PrimeWeights2} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : GrowthScale ω S G) (hmLarge : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hWdPos : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (hSizeParams5 : SizeParams ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (hUnitSizeParams : SizeParams ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (hHLe3 : (h : ℝ) ≤ 14 * m) (hPowLe46 : (m : ℝ) ^ 50 ≤ S)
    (hHeightLe24 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hTLeHalfG : T ≤ G / 2)
    (hWdLarge : 4 * S ^ 47 ≤ wd) (hOneLeProd6 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (hHasUnit : w.Has2 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (weightedThresholdSum m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hm0 : (0 : ℝ) < m := by linarith
  have hSPowLeG : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans hPowLe46
  have hMLeS : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := two_le_blockParam hmLarge
  have hmw : (12 : ℝ) ≤ rectangleScale (blockParam m) ∧ (rectangleScale (blockParam m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at hmLarge ⊢; linarith)
    unfold rectangleScale
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (blockParam m + 1) by omega)
    · exact_mod_cast (show 4 * (blockParam m + 1) ≤ m by unfold blockParam; omega)
  have hOneLeParameter : 1 ≤ profileHeightBound (blockParam m) := by
    unfold profileHeightBound
    have h1 : Real.log 2 ≤ Real.log (rectangleScale (blockParam m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have hParameterLeS : profileHeightBound (blockParam m) ≤ S := by
    unfold profileHeightBound
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < rectangleScale (blockParam m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have hTwoPowLeSQuarter : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply le_rpow_quarter_of_pow_four_le (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, IsDecreasingProfile (2 * m) ((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P) :=
    fun _ _ => weightedThresholdSum_isDecreasing hmLarge hk hWdPos hr0
  have hWeightCast : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ profileHeightBound (blockParam m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
    exact weightedThresholdSum_le_cap hmLarge hk hWdPos hr0 μ i
  have hMulSPowLeNext : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have hSPowThirtyLeFortySeven : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hFourMulSPowBound : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hHundredLeS 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have hTwoPowMulRatioBound : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have hScaledMEighthLeNinth : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans hTwoPowMulRatioBound
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := has_approx_of_layer_slicing w hreg hTwoPowLeSQuarter hOneLeParameter hParameterLeS hq₁ hSizeParams5 hUnitSizeParams ha hWeightCast hB he hHasUnit
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P i μ : ℝ) / profileHeightBound (blockParam m) - α))) := by
    funext P α i μ
    rw [leftLeaf_toNNReal]
    simp only [Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine has_of_le_bounds2 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneLeProd6 hWdPos.le
      linarith
    have hProdNonneg11 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneLeProd6 hWdPos.le
      linarith
    calc (2 : ℝ) ^ h / profileHeightBound (blockParam m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / profileHeightBound (blockParam m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hOneLeParameter) hProdNonneg11
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / profileHeightBound (blockParam m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have hMSqDivSNonneg : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / profileHeightBound (blockParam m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / profileHeightBound (blockParam m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hOneLeParameter) hMSqDivSNonneg
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := hTwoPowMulRatioBound
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

theorem threshold_block_parameter_bounds {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (hmLarge : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hOneLeWd : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (hLogMLeEll2 : Real.log m ≤ ℓ) (hEllLeM : ℓ ≤ m)
    (hEllPowLeM : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (blockParam m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (hMFourLeS : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (hKPos4 : (0 : ℝ) < k) (hWdLower : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((sampleCount B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ thresholdScale m wd r B / k ∧ thresholdScale m wd r B ^ c ≤ Y ∧ thresholdScale m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (sampleCount B : ℝ) / S) ≤ 1 / 2 ∧
      (sampleCount B : ℝ) * thresholdScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨hTwoLeB, hBUpper⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at hmLarge ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hm0 : (0 : ℝ) < m := by linarith
  have hEllNonneg : (0 : ℝ) ≤ ℓ := by linarith
  have hWdPos : (0 : ℝ) < wd := by linarith
  have hBLeM : B ≤ m := by unfold blockParam at hBUpper; omega
  have hBLeMReal : (B : ℝ) ≤ m := by exact_mod_cast hBLeM
  have hTwoLeBReal : (2 : ℝ) ≤ B := by exact_mod_cast hTwoLeB
  have hLogBLeEll : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) hBLeMReal).trans hLogMLeEll2
  have hN := layer_count_le hTwoLeB hℓ hLogBLeEll
  obtain ⟨witness, hW⟩ := layer_weight_nonneg_and_le hTwoLeB
  obtain ⟨hBoundL, hBoundR⟩ := threshold_scale_bounds hmLarge hTwoLeB hBUpper hr hWdPos
  rw [Real.coe_toNNReal _ witness]
  have hTermNonneg : 0 ≤ thresholdScale m wd r B := by linarith
  have hTermLeTwoMWidth : thresholdScale m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hTwoLeBReal
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have hBSqLeMSq : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hBLeMReal 2
  have hCountLeMSqLog : (sampleCount B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right hBSqLeMSq hEllNonneg
    linarith
  have hCountNonneg : (0 : ℝ) ≤ sampleCount B := Nat.cast_nonneg _
  have hLogProductLeEllMul : Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B * sampleCount B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN hCountNonneg (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have hScaledMCubeLeFourth : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hMLeMSq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have hScaledMSqEllLeCube : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hEllLeM (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) hOneLeWd
    linarith
  have hMSqLeMCube : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have hScaledMLeS : 18200 * (m : ℝ) ≤ S := by linarith
  have hTermLeFourMSqWidth : thresholdScale m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right hMLeMSq hWdPos.le
    linarith
  refine ⟨by omega, by unfold blockParam at hBUpper; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ hKPos4]
    linarith
  · refine (pow_le_pow_left₀ hTermNonneg ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc thresholdScale m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ hTermNonneg hTermLeFourMSqWidth 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have hFourLeBSq : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwoLeBReal 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hFourLeBSq
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B * (10 * (sampleCount B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B * sampleCount B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hEllLeM (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have hTwoMEllSqNonneg : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have hEllPowNonneg : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  hEllNonneg c
    have s1 : (sampleCount B : ℝ) * thresholdScale m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul hCountLeMSqLog hTermLeTwoMWidth hTermNonneg (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 hTwoMEllSqNonneg) hEllPowNonneg
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have hScaledFourthWidthBound := mul_le_mul_of_nonneg_left hEllPowLeM (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   hOneLeWd
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have hScaledFifthWidthBound := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have hFourthMulMEqFifth : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have hProdNonneg11 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (sampleCount B : ℝ) * thresholdScale m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := hScaledFourthWidthBound
      _ = 364 * ((m : ℝ) ^ 5 * wd) := hFourthMulMEqFifth
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end WeightedThresholdLeaves
end ZeroEstimates
