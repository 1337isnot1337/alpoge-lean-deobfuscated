/- Reading edition
Characterizes base-grid band membership and indicator sums, defines subset and tiered ramp
weight systems, and equates grid-based step profiles with bounded-step evaluations of
those weights. The names ramp_ratio_eq_blockVector and tieredRampWeight_rel_blockVector
mention a block vector that appears in neither statement. The first equates a ramp ratio
with shiftedRampWeight. The second relates tieredRampWeight to shiftedRampWeight and
extendedProfile3.
-/

module
public import P.Zeta.B.BaseGridAndFamilyConstructions
public import P.Zeta.C.CellIndicatorProfiles

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.Full2 ZetaTheory.DefectVanishesOn

variable {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (kl logTwoSteps : ℕ)

private theorem mem_baseGrid_band_iff {i : ℕ} {μ : ℝ} :
    μ ∈ (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [ExtendedGridPoint.schemeTensor, baseGrid2, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have hLogRatioLe : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have hLogRatioLe := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at hLogRatioLe
    constructor <;> linarith

private theorem sum_band_indicator_eq_zero (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i) :
    ∑ i ∈ S, F i * ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

private theorem sum_band_indicator_eq_ite (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ hBounds2
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).2
      exact hBounds2 (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).2
    have hBounds2 : i = n := by omega
    exact hnS (hBounds2 ▸ hi)

def shiftedColumnIndicator (f : ℕ → ℕ) : WeightSystem := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + logTwoSteps ∧ j < f (k + kl).toNat then 1 else 0

def subsetRampWeight (U : Finset ℕ) (r l : ℕ) : WeightSystem := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + logTwoSteps ∧ (k + kl).toNat ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0

def tieredRampWeight (m i : ℕ) : WeightSystem := fun j k =>
  if 0 ≤ k ∧ k < logTwoSteps then ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0)
  else if -(kl : ℤ) ≤ k ∧ k < 0 then (if j < m then 1 else 0) else 0

theorem step_profile_eq_toBoundedStep (f : ℕ → ℕ) :
    bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps) f = WeightSystem.toBoundedStep (shiftedColumnIndicator kl logTwoSteps f) h η := by
  funext j μ
  have hF : ∀ i, (if j < f i then ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ else 0 : ℝ≥0) =
      (if j < f i then 1 else 0) * ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ := by
    intro i
    split_ifs <;> simp
  have hK : (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).K = kl + logTwoSteps := rfl
  simp only [bandIndicatorProfile2, WeightSystem.toBoundedStep, shiftedColumnIndicator]
  rw [Finset.sum_congr rfl fun i _ => hF i, hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => by
        have := ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_band_indicator_eq_ite hh hη eta_le_one_div_fifty kl logTwoSteps _ _ hμ n hn, hn]
      simp only [Finset.mem_range, Int.toNat_natCast]
      by_cases h1 : n < kl + logTwoSteps
      · rw [if_pos h1]
        by_cases h2 : j < f n
        · rw [if_pos h2, if_pos ⟨by omega, by omega, h2⟩]
        · rw [if_neg h2, if_neg fun h => h2 h.2.2]
      · rw [if_neg h1, if_neg fun h => h1 (by omega)]
  · rw [if_neg hμ]
    exact sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => hμ ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).1

theorem subset_ramp_eq_toBoundedStep (U : Finset ℕ) (r l : ℕ) :
    linearDecayProfile (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps) U r l = WeightSystem.toBoundedStep (subsetRampWeight kl logTwoSteps U r l) h η := by
  funext j μ
  have hK : (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).K = kl + logTwoSteps := rfl
  have hF : ∀ i, (((r - (l + j) : ℕ) : ℝ≥0) / ((r : ℝ≥0) * ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ) :
      ℝ≥0) = ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) * ((baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps).schemeTensor i).indicator 1 μ := by
    intro i
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp only [linearDecayProfile, WeightSystem.toBoundedStep, subsetRampWeight, smul_eq_mul, hK]
  rw [Finset.sum_congr rfl fun i _ => hF i]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => by
        have := ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_band_indicator_eq_ite hh hη eta_le_one_div_fifty kl logTwoSteps _ (fun _ => ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0)) hμ n hn, hn]
      simp only [Finset.mem_filter, Int.toNat_natCast]
      by_cases h1 : n ∈ U ∧ n < kl + logTwoSteps
      · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.1⟩]
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.2.2, by omega⟩]
  · rw [if_neg hμ]
    exact sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => hμ ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).1

theorem tieredWeight_eq_toBoundedStep {κ m : ℕ} (α : CoordIndex2 κ m) :
    tieredWeight (baseGrid2 h η hh hη eta_le_one_div_fifty kl logTwoSteps) kl kl logTwoSteps α = WeightSystem.toBoundedStep (tieredRampWeight kl logTwoSteps m α.2) h η := by
  funext j μ
  simp only [tieredWeight, WeightSystem.toBoundedStep, tieredRampWeight, Nat.sub_self]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => by
        have := ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).2
        omega]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_band_indicator_eq_ite hh hη eta_le_one_div_fifty kl logTwoSteps _ _ hμ n hn]
      generalize ⌈Real.log (μ / h) / η⌉ - 1 = c at hn ⊢
      simp only [Finset.mem_Ico]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg hμ]
    exact sum_band_indicator_eq_zero hh hη eta_le_one_div_fifty kl logTwoSteps _ _ fun i _ hm => hμ ((mem_baseGrid_band_iff hh hη eta_le_one_div_fifty kl logTwoSteps).1 hm).1

theorem ramp_ratio_eq_blockVector {r : ℕ} (hr : 1 ≤ r) (l j : ℕ) (k : ℤ) :
    ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) = shiftedRampWeight r l j k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [shiftedRampWeight]
  rw [← NNReal.coe_inj, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_natCast]
  rcases le_or_gt (l + j) r with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      rw [sub_div, div_self hr'.ne']
    · rw [sub_nonneg, div_le_one hr']
      exact_mod_cast h
  · rw [show r - (l + j) = 0 by omega, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, le_div_iff₀ hr', one_mul]
    exact_mod_cast h.le

theorem tieredRampWeight_rel_blockVector {m : ℕ} (hm : 1 ≤ m) (hLogTwoStepsEq : logTwoSteps = ⌈Real.log 2 / η⌉₊) (i j : ℕ) (k : ℤ) :
    (0 ≤ k → k < logTwoSteps → tieredRampWeight kl logTwoSteps m i j k = shiftedRampWeight m i j k / 5) ∧
      min 1 (5 * tieredRampWeight kl logTwoSteps m i j k) = extendedProfile3 m η (-(kl : ℤ)) i j k := by
  have hRatioEq : ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0) = shiftedRampWeight m i j k / 5 := by
    rw [← ramp_ratio_eq_blockVector hm i j k, Nat.sub_sub, div_div, mul_comm (5 : ℝ≥0)]
  have hK : (0 ≤ k ∧ k < (logTwoSteps : ℤ)) ↔ (0 ≤ k ∧ k < ⌈Real.log 2 / η⌉) := by
    constructor
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil]
      have : k < ⌈Real.log 2 / η⌉₊ := by rw [← hLogTwoStepsEq]; exact_mod_cast h1
      exact_mod_cast Nat.lt_ceil.1 this
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil] at h1
      have : k < ⌈Real.log 2 / η⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
      rw [← hLogTwoStepsEq] at this
      exact_mod_cast this
  have hom : shiftedRampWeight m i j k ≤ 1 := by
    simp only [shiftedRampWeight]
    rw [Real.toNNReal_le_one]
    have : 0 ≤ ((i : ℝ) + j) / m := by positivity
    linarith
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · simp only [tieredRampWeight]
    rw [if_pos ⟨h0, h1⟩, hRatioEq]
  · simp only [tieredRampWeight, extendedProfile3]
    by_cases hA : 0 ≤ k ∧ k < (logTwoSteps : ℤ)
    · rw [if_pos hA, if_pos (hK.1 hA), hRatioEq, mul_div_cancel₀ _ (by norm_num : (5 : ℝ≥0) ≠ 0)]
      exact min_eq_right hom
    · rw [if_neg hA, if_neg fun h => hA (hK.2 h)]
      split_ifs <;> simp

end ZetaTheory.Base
