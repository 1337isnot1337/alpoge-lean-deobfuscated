/- Reading edition
Shows scheme intervals are disjoint, evaluates the indicator profile on and off these
intervals, and proves the band profile is decreasing, band constant, bounded by one and
supported between β and 3h.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.ZeroEstimates.W.WeightPairingNormEstimates


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ModulusSelection4.BandProfile2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.DefectVanishesOn

theorem scheme_interval_unique {g : ExtendedGridPoint} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.schemeTensor i) (h' : μ ∈ g.schemeTensor i') : i = i' := by
  simp only [ZeroEstimates.ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at h h'
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.etaPos.le)) g.betaPos.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.etaPos.le)) g.betaPos.le
    linarith [h.1, h'.2]

theorem profile_eval_on_interval {g : ExtendedGridPoint} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i) (j : ℕ) :
    Full2.bandIndicatorProfile2 g f j μ = if j < f i then 1 else 0 := by
  simp only [Full2.bandIndicatorProfile2]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.schemeTensor b := fun hb' => hb (scheme_interval_unique hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem profile_eval_outside {g : ExtendedGridPoint} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.schemeTensor i) (j : ℕ) :
    Full2.bandIndicatorProfile2 g f j μ = 0 := by
  simp only [Full2.bandIndicatorProfile2]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem band_profile_properties {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ logTwoSteps : ℕ)
    (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) :
    ZeroEstimates.IsDecreasingProfile n (Full2.bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) ∧
      (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).IsBandConstant (Full2.bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) ∧
      (∀ j μ, (Full2.bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (Full2.bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) j μ ≠ 0 → (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (Full2.bandIndicatorProfile2 (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).K, μ ∈ (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).schemeTensor i
    · obtain ⟨i, hi, hMuCell⟩ := hμ
      rw [profile_eval_on_interval _ hi hMuCell]
      split_ifs <;> simp
    · push_neg at hμ
      rw [profile_eval_outside _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => profile_eval_outside _ hμ j⟩, hle, fun j μ hNonzero => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [ZeroEstimates.ExtendedGridPoint.schemeTensor]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).K, μ ∈ (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).schemeTensor i
    · obtain ⟨i, hi, hMuCell⟩ := hμ
      rw [profile_eval_on_interval _ hi hMuCell, profile_eval_on_interval _ hi hMuCell]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [profile_eval_outside _ hμ, profile_eval_outside _ hμ]
  · funext μ
    simp only [Full2.bandIndicatorProfile2, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ FullBandAssembly.activeBandIndices η i₀ logTwoSteps then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [profile_eval_on_interval _ hi hμ, profile_eval_on_interval _ hi hμ']
  · by_cases hμ : ∃ i < (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).K, μ ∈ (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).schemeTensor i
    · obtain ⟨i, hi, hMuCell⟩ := hμ
      simp only [ZeroEstimates.ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hMuCell
      have hβ := (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).betaPos
      have hIMulEtaNonneg : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp hIMulEtaNonneg)) hMuCell.1
      · have hSuccLeIndexSum : ((i : ℝ) + 1) ≤ ((i₀ + logTwoSteps : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp  ((i + 1) * η) ≤
            (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp (((i₀  + logTwoSteps : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSuccLeIndexSum hη.le)) hβ.le
        have h2 : (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp  (((i₀ + logTwoSteps : ℕ) : ℝ) * η) = h * Real.exp (logTwoSteps * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + logTwoSteps : ℕ) : ℝ) * η) = h * Real.exp (logTwoSteps * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have hKTwoLtLogDivEtaAddOne : (logTwoSteps : ℝ) < Real.log 2 / η + 1 := by
          rw [hKTwoLower]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have hKTwoMulEtaLtLogAddEta : (logTwoSteps : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right hKTwoLtLogDivEtaAddOne hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have hLogThreeHalves : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have hLogThreeSplit : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (logTwoSteps : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (logTwoSteps * η) < 3 := by
          calc Real.exp (logTwoSteps * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (logTwoSteps * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * Real.exp ((i + 1) * η) := hMuCell.2
        linarith
    · push_neg at hμ
      exact absurd (profile_eval_outside _ hμ j) hNonzero

end ZetaTheory.Base.ModulusSelection4.BandProfile2
