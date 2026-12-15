/- Reading edition
Compares step profiles of two rectangle representations differing by at most one count on
cells inside a window, bounding weighted differences and their integrals by the window
endpoint.
-/

module
public import P.AuxiliaryBounds.T.TwoCoordinateFamilyReindexing
public import P.AuxiliaryBounds.L.LogShellStepIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.StepDifference
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem tagNode_none (x y : ν) (hxy : x ≠ y) : optionOtherIndicesEquiv x y hxy none = x := rfl

omit [Fintype ν] in
theorem option_other_indices_equiv_some_inr (x y : ν) (hxy : x ≠ y) (u : Unit) : optionOtherIndicesEquiv x y hxy (some (.inr u)) = y := rfl

theorem step_eq_on_cell2 {g : ExtendedGridPoint} (S : RectangleRepresentation g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i) (m : ℕ) :
    S.toBoundedStep m μ = if m < S.f i then S.φ i else 0 := by
  unfold RectangleRepresentation.toBoundedStep
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.windowBand j := fun h => Set.disjoint_left.mp (ShellStepIntegrals.shells_disjoint g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem step_eq_zero_off_cells2 {g : ExtendedGridPoint} (S : RectangleRepresentation g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) (m : ℕ) :
    S.toBoundedStep m μ = 0 := by
  unfold RectangleRepresentation.toBoundedStep
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem step_eq_indicator_of_phi_one {g : ExtendedGridPoint} (S : RectangleRepresentation g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.toBoundedStep m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [step_eq_on_cell2 S hi hμ, h1]
  split_ifs <;> simp

theorem measurable_coe_to_bounded_step {g : ExtendedGridPoint} (S : RectangleRepresentation g) (m : ℕ) : Measurable fun μ => (S.toBoundedStep m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.windowBand i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem mem_window_of_count_ne {g : ExtendedGridPoint} {A B : RectangleRepresentation g} {lo hi : ℝ} (hD : IsUnitDecrementOnBand A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.windowBand i) (hNonzero : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 hNonzero
  have hμ' := hμ
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ'
  unfold gridValue at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem step_diff_zero_or_one {g : ExtendedGridPoint} {A B : RectangleRepresentation g} {lo hi : ℝ} (hD : IsUnitDecrementOnBand A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.windowBand i ∧ A.f i ≠ B.f i ∧ (A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hILtK2, hμ⟩ := h
    obtain ⟨hSame, h2, h3, -⟩ := hD i
    rw [step_eq_indicator_of_phi_one A hILtK2 hμ (hφ i), step_eq_indicator_of_phi_one B hILtK2 hμ (by rw [← hSame]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases hLowerBound17 : m < B.f i
      · left; simp [hA, hLowerBound17]
      · right; exact ⟨i, hILtK2, hμ, by omega, by simp [hA, hLowerBound17]⟩
    · have hLowerBound17 : ¬ m < B.f i := by omega
      left; simp [hA, hLowerBound17]
  · push Not at h
    left; simp [step_eq_zero_off_cells2 A h, step_eq_zero_off_cells2 B h]

theorem weighted_step_diff_bounds {g : ExtendedGridPoint} {A B : RectangleRepresentation g} {lo hi betaScale2 : ℝ} (hD : IsUnitDecrementOnBand A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (hScaleLower14 : 0 ≤ betaScale2) (m : ℕ) (μ : ℝ) :
    0 ≤ betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ) ∧
      betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => betaScale2) μ := by
  rcases step_diff_zero_or_one hD hφ m μ with h0 | ⟨i, -, hμ, hNonzero, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => hScaleLower14) μ⟩
  · have hw := mem_window_of_count_ne hD hμ hNonzero
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨hScaleLower14, le_rfl⟩

theorem sum_weighted_step_diff_le {g : ExtendedGridPoint} {A B : RectangleRepresentation g} {lo hi betaScale2 : ℝ} (hD : IsUnitDecrementOnBand A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (hScaleLower14 : 0 ≤ betaScale2) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => betaScale2) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hILtK2, hMuSpec⟩ := hμ
    obtain ⟨hSame, h2, h3, -⟩ := hD i
    have hAv := step_eq_indicator_of_phi_one A hILtK2 hMuSpec (hφ i)
    have hPhiApplied := step_eq_indicator_of_phi_one B hILtK2 hMuSpec (by rw [← hSame]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ) = 0 := fun m => by simp [hAv, hPhiApplied, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => hScaleLower14) μ
    · have hw := mem_window_of_count_ne hD hMuSpec he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ)
          ≤ ∑ m ∈ Finset.range n, betaScale2 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ hScaleLower14
            rw [hAv, hPhiApplied]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ betaScale2 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [hScaleLower14]
  · push Not at hμ
    simp only [step_eq_zero_off_cells2 A hμ, step_eq_zero_off_cells2 B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => hScaleLower14) μ

theorem sum_integral_step_diff_le {g : ExtendedGridPoint} {A B : RectangleRepresentation g} {lo hi betaScale2 : ℝ} (hD : IsUnitDecrementOnBand A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (hScaleLower14 : 0 ≤ betaScale2) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ) ≤ betaScale2 * hi := by
  have hIndicatorIntegrable : Integrable ((Set.Ioc lo hi).indicator fun _ => betaScale2) := by
    have hc : IntegrableOn (fun _ : ℝ => betaScale2) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' hIndicatorIntegrable.restrict
      (measurable_const.mul ((measurable_coe_to_bounded_step A m).sub (measurable_coe_to_bounded_step B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (weighted_step_diff_bounds hD hφ hScaleLower14 m μ).1]
        exact (weighted_step_diff_bounds hD hφ hScaleLower14 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, betaScale2 * ((A.toBoundedStep m μ : ℝ) - B.toBoundedStep m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => betaScale2) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) hIndicatorIntegrable.restrict
          (fun μ => sum_weighted_step_diff_le hD hφ hScaleLower14 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => betaScale2) μ :=
        setIntegral_le_integral hIndicatorIntegrable (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => hScaleLower14) μ)
    _ ≤ betaScale2 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) hScaleLower14

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {betaScale2 : ℝ}
  {frame4 : ProfilePerturbationData w sc g c (OtherIndices2 x y) Unit (RemainingCoordinates w AlgNumbers x y) (ResidueVector w.D (AlgNumbers y)) (AlgNumbers x) (remainingModuli AlgNumbers x y)}

variable {lo hi : ℝ}

theorem band_gap_bound_of_window (h : singleRectangleChange (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (hScaleLower14 : g.β ≤ betaScale2)
    (hActUpper : betaScale2 ≤ lo ∨ betaScale2 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ betaScale2 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ hNonzero
  rw [hA τ, hB τ] at hNonzero ⊢
  rcases step_diff_zero_or_one hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 hNonzero
  · rw [h1, mul_one]
    have hw := mem_window_of_count_ne hD hμ hne'
    have hActivityLeLo : betaScale2 ≤ lo := hActUpper.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.beta_pos.le (one_le_pow₀ hT)).trans hScaleLower14, hActivityLeLo.trans hw.1.le⟩

theorem window_property_of_activity (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) (h : singleRectangleChange (g := g) a x y τ lo hi) : frame4.IntervalBounds2 lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := hSumHeightLe
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ hNonzero
  simp only [ha, hτ, tagNode_none, option_other_indices_equiv_some_inr, hA, hB] at hNonzero
  rcases step_diff_zero_or_one hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 hNonzero
  · exact (mem_window_of_count_ne hD hμ hne').imp le_of_lt id

theorem firstDefect_le_weight_mul_hi (hSumHeightLe : MatchesReindexedFamily x y hxy X a τ betaScale2 frame4) (h : singleRectangleChange (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : frame4.D₁ ≤ frame4.betaScale2 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := hSumHeightLe
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have hActivityNonneg : 0 ≤ frame4.betaScale2 := g.beta_pos.le.trans frame4.base_le
  have hb : ∀ m μ, ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) =
      frame4.betaScale2 * (((A τ).toBoundedStep m μ : ℝ) - (B τ).toBoundedStep m μ) := by
    intro m μ
    simp only [ProfilePerturbationData.b, ha, hτ, tagNode_none, option_other_indices_equiv_some_inr, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ hActivityNonneg]
    ring
  unfold ProfilePerturbationData.D₁ positiveProfileGap
  simp only [hb]
  exact sum_integral_step_diff_le hD hφ hActivityNonneg hlo.1 hlo.2 sc.n

end ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing.StepDifference
