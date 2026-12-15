/- Reading edition
Shows that a local partition element satisfies the bounded strip condition with parameters
√T and T⁻³ when its entropy is at most T¹ᐟ⁴.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ZetaTheory.LocalPartitionStrip
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem partition_bounded_strip_of_entropy_le (w : Quantitative2.Setup2 L) {Γ : Type} {Y : SampleDomain → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : AuxiliaryTheory.PrimeCoordinates.H Y ≤ T ^ (1 / 4 : ℝ)) : NearBoundedPoint w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (partitionValue w.W Y) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr hTPos
  have hASq : (a : ℝ) ^ 2 = T := Real.sq_sqrt hTPos.le
  refine ⟨(partitionValue w.W Y).truncate2 a, isBoundedBy_truncate a _, ?_⟩
  have hd := HasGaussianMoments.dist_truncate_eq (gaussian_moments_partitionElement (W := w.W) hY) (le_refl (norm2 (partitionValue w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : norm2 (partitionValue w.W Y) ^ 2 = AuxiliaryTheory.PrimeCoordinates.H Y := normFromZero_partitionElement_sq hY
  rw [hASq, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos _
  have hUFourth : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hUGeHundred : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [hUFourth]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with hWitness
  have hVPos : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have hVSmall : v ≤ 1 / 100 := by
    rw [hWitness, one_div]
    exact inv_anti₀ (by norm_num) hUGeHundred
  have hHeightNonneg : 0 ≤ AuxiliaryTheory.PrimeCoordinates.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * AuxiliaryTheory.PrimeCoordinates.H Y / T with hq
  have hQNonneg : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← hUFourth, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have hQPowLe : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ hQNonneg hqv 20
  have hsq : dist (partitionValue w.W Y) ((partitionValue w.W Y).truncate2 a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have hTCubeInv : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← hUFourth, hWitness]
      ring
    have hTQPowLe : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← hUFourth]; exact mul_le_mul_of_nonneg_left hQPowLe (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [hTCubeInv]
    calc dist (partitionValue w.W Y) ((partitionValue w.W Y).truncate2 a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := hTQPowLe
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end ZetaTheory.LocalPartitionStrip

end
