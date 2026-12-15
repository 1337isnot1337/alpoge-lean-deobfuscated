/- Reading edition
Assembles size parameters, a growth scale regularity and height constraints to derive the
property for clipped weighted threshold profiles with explicit bound and error m⁻³⁰.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.G.GaloisTwistedLayerSlicing
public import P.AuxiliaryBounds.H.HasPropertyMonotonicity
public import P.AuxiliaryBounds.W.WeightedThresholdLeafEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace WeightedThresholdLeaves
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.RectangleRepresentation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem has_weighted_threshold_left_leaves {w : Setup2 L} {ω : PrimeWeights2} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.GrowthScale ω S G) (hmLarge : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (hWdPos : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (hSizeParams5 : w.SizeParams ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (hUnitSizeParams : w.SizeParams ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (hHLe3 : (h : ℝ) ≤ 14 * m) (hPowLe46 : (m : ℝ) ^ 50 ≤ S)
    (hHeightLe24 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hTLeHalfG : T ≤ G / 2)
    (hWdLarge : 4 * S ^ 47 ≤ wd) (hOneLeProd6 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (hHasUnit : w.Has2 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (weightedThresholdSum m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
  have hm0 : (0 : ℝ) < m := by linarith
  have hSPowFiftyLeG : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans hPowLe46
  have hMLeS : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := ZeroEstimates.WeightedThresholdLeaves.two_le_blockParam hmLarge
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
  have hTwoPowHLeQuarterPowS : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply ZeroEstimates.WeightedThresholdLeaves.le_rpow_quarter_of_pow_four_le (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, IsDecreasingProfile (2 * m) ((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P) :=
    fun _ _ => ZeroEstimates.WeightedThresholdLeaves.weightedThresholdSum_isDecreasing hmLarge hk hWdPos hr0
  have hWeightCast : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ profileHeightBound (blockParam m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
    exact ZeroEstimates.WeightedThresholdLeaves.weightedThresholdSum_le_cap hmLarge hk hWdPos hr0 μ i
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
  have hL := ZeroEstimates.Field.Quantitative2.has_approx_of_layer_slicing w hreg hTwoPowHLeQuarterPowS hOneLeParameter hParameterLeS hq₁ hSizeParams5 hUnitSizeParams ha hWeightCast hB he hHasUnit
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd r μ i / profileHeightBound (blockParam m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (weightedThresholdSum m k wd r μ i).toNNReal) P i μ : ℝ) / profileHeightBound (blockParam m) - α))) := by
    funext P α i μ
    rw [ZeroEstimates.WeightedThresholdLeaves.leftLeaf_toNNReal]
    simp only [Real.coe_toNNReal _ (weightedThreshold_nonneg m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine ZeroEstimates.Field.Quantitative2.WeightedThresholdLeaves.has_of_le_bounds2 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneLeProd6 hWdPos.le
      linarith
    have hWeightedPowerNonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hOneLeProd6 hWdPos.le
      linarith
    calc (2 : ℝ) ^ h / profileHeightBound (blockParam m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / profileHeightBound (blockParam m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hOneLeParameter) hWeightedPowerNonneg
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

end WeightedThresholdLeaves
end ZeroEstimates.Field.Quantitative2
