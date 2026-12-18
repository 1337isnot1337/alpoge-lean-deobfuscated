/- Reading edition
Field version constructing rational approximations to partition, index and adapted-path
elements with field-dependent bounds, compatible with reductions at a chosen family of
primes.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.R.RationalNearPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem exists_moment_cutoff {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, hLEqLogRatio⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, hkEqCeilAddTwenty⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, haEqExpSigmaSqrt⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← hLEqLogRatio]
  have hSigmaPos : 0 < σ := by linarith
  have hOneLeSigmaDivDelta : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLNonneg : 0 ≤ L := hLEqLogRatio ▸ Real.log_nonneg hOneLeSigmaDivDelta
  have hExpLEqRatio : Real.exp L = σ / δ := hLEqLogRatio ▸ Real.exp_log (by positivity)
  have hOneLe29 : 1 ≤ k := by omega
  have hTwoLAddTwentyLeK : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [hkEqCeilAddTwenty]; push_cast; linarith
  have hkLeTwoLAddTwentyOne : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [hkEqCeilAddTwenty]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hOneLe29
  have ha0 : 0 < a := by rw [haEqExpSigmaSqrt]; positivity
  have haSqEq : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [haEqExpSigmaSqrt, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, hOneLe29, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [haSqEq]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, haSqEq]
    have hTwoLAddOneLeRatioSq : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, hExpLEqRatio] at this
      nlinarith
    have hkLeScaledRatioSq : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have hRatioPowExpLeExpTwoK : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, hExpLEqRatio]
        ring
      linarith
    have hExpThirtyEightLower : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have hExpFortyLower : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have hSigmaEqDeltaMulRatio : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have htPos : 0 < t := by positivity
    have hSigmaSqEqDeltaSqMulTSq : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [hSigmaEqDeltaMulRatio]; ring
    rw [hSigmaSqEqDeltaSqMulTSq]
    have hExpOneSqNonneg : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have hExpOneSqLe : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [haEqExpSigmaSqrt]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem exists_rat_near_adapted (w : Setup2 L) {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : norm2 (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supportedSet * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.SubFamily, dist (w.reduce2 P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, hOneLe29, haBound, hra⟩ := exists_moment_cutoff hσ hδ hδ₁
  have hParameterNonneg : 0 ≤ w.supportedSet := by have := w.reduction8.hundred; linarith
  have hm : mass2 (w.W.M.Sub Unit) = 1 := w.W.mass
  have hFxComponentZero : (w.W.F x).mean2 = 0 := InFixedPolar.mean2 (polar_of_adapted_path hx)
  have hDeltaThirdPos : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have hCoeAEq : (a' : ℝ) = a := rfl
  have hAnnrealPos : 0 < a' := by rw [← NNReal.coe_pos, hCoeAEq]; exact ha0
  obtain ⟨hfin, hD⟩ := w.reduction8.scaledPartitionFamily x (δ / 3) 0 hDeltaThirdPos a' hx
  set z := ((w.W.F x).discretize (δ / 3) 0 hDeltaThirdPos).truncate2 a' with hz
  have hR : IsBoundedBy z (a' : ℝ) := isBoundedBy_truncate a' _
  have hRatExtension := ZeroEstimates.Field.Ext.IsRat.center2 hfin hR
  have hDistFxLeHalf : dist (w.W.F x) ((w.W.F x).truncate2 a') ≤ δ / 2 := by
    have h := HasGaussianMoments.dist_truncate_eq (gaussian_moments_of_adapted hx) hn hAnnrealPos hOneLe29
    rw [hCoeAEq] at h
    have h2 : dist (w.W.F x) ((w.W.F x).truncate2 a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h haBound
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).truncate2 a')]
  have hDistToFxLeThird : dist ((w.W.F x).discretize (δ / 3) 0 hDeltaThirdPos) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := Filtration2.dist_discretize_le (θ := 0) hDeltaThirdPos (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).truncate2 a') ≤ δ / 3 := by
      have := (Filtration2.lipschitz_truncate a').dist_le_mul ((w.W.F x).discretize (δ / 3) 0 hDeltaThirdPos) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans hDistToFxLeThird
    have h2 := dist_triangle z ((w.W.F x).truncate2 a') (w.W.F x)
    rw [dist_comm ((w.W.F x).truncate2 a')] at h2
    linarith
  obtain ⟨hc1, hDistZBound⟩ := PrimeCoordinates.dist_truncation_le hm z hFxComponentZero
  have hyx : dist z.center2 (w.W.F x) ≤ δ := by linarith
  refine ⟨z.center2, hRatExtension.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [hCoeAEq]; linarith
  · have : norm2 (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  hParameterNonneg)
  · have h1 : w.reduce2 P z.center2 = w.toLocalExpansionData.restrictValue (w.primePoint P hP) z.center2 := by
      rw [Setup2.reduce2, dif_pos hP] <;> rfl
    have h2 : w.toLocalExpansionData.restrictValue (w.primePoint P hP) (w.W.F x) = (w.A.res P).F x :=
      ZeroEstimates.Field.LocalExpansionData.reduce_filtration_of_adapted w.toLocalExpansionData (w.primePoint P hP) x hx
    rw [h1, ← h2]
    exact (ZeroEstimates.Field.LocalExpansionData.lipschitz_reduce w.toLocalExpansionData _ _ _).trans hyx

theorem exists_rat_near_partition (w : Setup2 L) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : AuxiliaryTheory.PrimeCoordinates.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supportedSet * (σ + 1)) ∧ dist y (partitionValue w.W Z) ≤ δ ∧
      ∀ P ∈ w.SubFamily, dist (w.reduce2 P y) (partitionValue (w.A.res P) Z) ≤ δ := by
  have hn : norm2 (partitionValue w.W Z) ≤ σ := by
    have h2 : norm2 (partitionValue w.W Z) ^ 2 ≤ σ ^ 2 := by rw [normFromZero_partitionElement_sq hDataZ]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact exists_rat_near_adapted w (partitionPath_isAdapted hDataZ) hσ hδ hδ₁ hn

theorem exists_rat_near_index (w : Setup2 L) (I : Finset CoordSlot) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : norm2 (indexElement w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.supportedSet * (σ + 1)) ∧ dist y (indexElement w.W I) ≤ δ ∧
      ∀ P ∈ w.SubFamily, dist (w.reduce2 P y) (indexElement (w.A.res P) I) ≤ δ := by
  exact exists_rat_near_adapted w (negStep_top_adapted I) hσ hδ hδ₁ hn

end ZeroEstimates.Field.Quantitative2
