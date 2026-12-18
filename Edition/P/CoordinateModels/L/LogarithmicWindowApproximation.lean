/- Reading edition
Approximates admissible weights supported on (2, p/2) by weighted interval indicators in
logarithmic L² distance and computes moments and error bounds for disjoint windows.
-/

module
public import P.PrimeCoordinates.W.WindowGeneratorConeAndGramFormulasPart2
import P.CoordinateModels.W.WindowStepApproximationOnCentralRange
import P.PrimeCoordinates.S.ScalingInvarianceOfAdmissibleWeightsPart2

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates ProjectionDecomposition

def admissibleWindow (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def isWindowWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := isAdmissibleWeight p γ ∧ ∀ μ ∉ admissibleWindow p, γ μ = 0
def indicatorWeight (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def windowOne (p : ℕ) : ℝ → ℝ≥0 := (admissibleWindow p).indicator 1
def logInner (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p
def logIntegral (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure p
def logDistSq (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem isWindowWeight.topPath : isWindowWeight p 0 := ⟨DigitCombination.zero_weight_admissible, fun _ _ => rfl⟩
theorem isWindowWeight.add (h : isWindowWeight p γ) (h' : isWindowWeight p γ') : isWindowWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem isWindowWeight.smul (h : isWindowWeight p γ) (c : ℝ≥0) : isWindowWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem isWindowWeight.sub2 (h : isWindowWeight p γ) (h' : Measurable γ') : isWindowWeight p (γ - γ') :=
  ⟨h.1.sub2 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem isWindowWeight.sum2 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, isWindowWeight p (f i)) :
    isWindowWeight p (∑ i ∈ s, f i) :=
  ⟨DigitCombination.admissible_sum fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem isWindowWeight_indicator (h : isAdmissibleWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ admissibleWindow p) :
    isWindowWeight p (U.indicator γ) :=
  ⟨h.indicator3 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem isWindowWeight_windowOne : isWindowWeight p (windowOne p) :=
  isWindowWeight_indicator (U := admissibleWindow p) DigitCombination.is_admissible_weight_one measurableSet_Ioo le_rfl
theorem isWindowWeight_windowIndicator (h : joinShiftedUnit η l ⊆ admissibleWindow p) : isWindowWeight p (windowIndicator η l) :=
  isWindowWeight_indicator (U := joinShiftedUnit η l) DigitCombination.is_admissible_weight_one measurableSet_Ioo h
theorem isWindowWeight_identityIndicator (hU : MeasurableSet U) (h : U ⊆ admissibleWindow p) : isWindowWeight p (indicatorWeight U) := isWindowWeight_indicator isAdmissibleWeight.id2 hU h
theorem logDistSq_eq (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    logDistSq p γ γ' = logInner p γ γ + logInner p γ' γ' - 2 * logInner p γ γ' :=
  isAdmissibleWeight.integral_sub_sq_eq ProjectionDecomposition.log_measure_compl_Ico_eq_zero h h'
theorem logInner_add_right (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    logInner p δ (γ + γ') = logInner p δ γ + logInner p δ γ' := by
  simp only [logInner, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero)
    (by simpa using (hδ.mul h').integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero)
omit [Fact p.Prime] in
private theorem integrable_sq_diff (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure p) :=
  ((h.profile_mem_lp_two ProjectionDecomposition.log_measure_compl_Ico_eq_zero).sub (h'.profile_mem_lp_two ProjectionDecomposition.log_measure_compl_Ico_eq_zero)).integrable_sq
private theorem logDistSq_triangle (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    logDistSq p γ γ' ≤ 2 * logDistSq p γ δ + 2 * logDistSq p δ γ' := by
  have hIntegrableLeftDiff := (integrable_sq_diff h hδ).const_mul 2
  have hIntegrableRightDiff := (integrable_sq_diff hδ h').const_mul 2
  rw [logDistSq, logDistSq, logDistSq, ← integral_const_mul, ← integral_const_mul, ← integral_add hIntegrableLeftDiff hIntegrableRightDiff]
  refine integral_mono (integrable_sq_diff h h') (hIntegrableLeftDiff.add hIntegrableRightDiff) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem exists_orthogonal_window (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2)
    (short : 5 * b < 6 * a) :
    ∃ η l, PrimeCoordinates.WindowParameterBounds p η l ∧ lo η l = a ∧ upperWindow η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : upperWindow (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [upperWindow]; field_simp; ring
  exact ⟨_, _, window_parameters_of_bounds hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem exists_continuous_approx (h : isWindowWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ isAdmissibleWeight p g ∧ logDistSq p γ ((admissibleWindow p).indicator g) ≤ ε := by
  have hL := h.1.profile_mem_lp_two ProjectionDecomposition.log_measure_compl_Ico_eq_zero
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (logMeasure p) := by simpa using hL
  obtain ⟨f, hf, hIntegralErrorLe⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (logMeasure p) := by simpa using hIntegralErrorLe
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((admissibleWindow p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ admissibleWindow p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with hErrorNonneg19 | hErrorNonneg19
      · rw [Real.coe_toNNReal _ hErrorNonneg19]
      · rw [Real.toNNReal_of_nonpos hErrorNonneg19, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem exists_window_combination_approx (hp : 7 ≤ p) (h : isWindowWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, PrimeCoordinates.WindowParameterBounds p (η i) (l i) ∧ joinShiftedUnit (η i) (l i) ⊆ admissibleWindow p) ∧
      logDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, hGMeasurable, hg, hGApprox⟩ := exists_continuous_approx h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, hWindowApprox⟩ :=
    exists_cellDecomposition hp isOpen_Ioo subset_rfl hGMeasurable hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • windowIndicator η (e i) = ∑ l ∈ Λ, g (lo η l) • windowIndicator η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hLogDistSqLt : logDistSq p ((admissibleWindow p).indicator g) (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) < ε / 4 := hWindowApprox
  have hS := DigitCombination.admissible_sum fun l (_ : l ∈ Λ) => (window_indicator_admissible (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [logDistSq_triangle (δ := (admissibleWindow p).indicator g) h.1 hS (hg.indicator3 measurableSet_Ioo)]
theorem exists_routing_approx (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ admissibleWindow p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ DigitCombination.SeparatedWindows p η Λ ∧ (∀ l ∈ Λ, joinShiftedUnit η l ⊆ U) ∧
      logDistSq p (indicatorWeight U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  exists_cellDecomposition hp hU h continuous_real_toNNReal isAdmissibleWeight.id2 hε
omit [Fact p.Prime] in
private theorem eq_sum_windowIndicator {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ joinShiftedUnit η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowIndicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hMuMemCell⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowIndicator, Set.indicator_of_notMem fun h' =>
         e (DigitCombination.window_eq_of_mem_both h.hDisjoint7 hl' hl h' hMuMemCell)]]
    simp [windowIndicator, hMuMemCell, on l hl μ hMuMemCell]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem identityIndicator_union_apply {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ joinShiftedUnit η l) :
    (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.routing_lower_bound]) (by linarith [hP.eta_lt_quarter])
  rw [indicatorWeight, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem identityIndicator_union_eq_zero {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) :
    indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ = 0 := by
  rw [indicatorWeight, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrable_pow_mul_window (n : ℕ) :
    Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) (logMeasure p) := by
  have : (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (joinShiftedUnit η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
  rw [this]; exact (integrable_indicator_iff (s := joinShiftedUnit η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem routing_union_moments {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) :
    logInner p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) =
      ∑ l ∈ Λ, (upperWindow η l ^ 2 - lo η l ^ 2) / 2 ∧
    logIntegral p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) = ∑ l ∈ Λ, (upperWindow η l - lo η l) ∧
    logDistSq p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) ≤
      (η * lam) ^ 2 * (Λ.card * dyadicScale η) := by
  have hA (l : ℝ) := (window_indicator_admissible (p := p) η l).integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := eq_sum_windowIndicator (F := fun _ μ => μ ^ n) h
    (f := fun μ => (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [identityIndicator_union_apply h hl hμ])
    (fun μ hμ => by simp [identityIndicator_union_eq_zero hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (WindowParameterBounds.window_indicator_moments (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrable_pow_mul_window 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (WindowParameterBounds.window_indicator_moments (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrable_pow_mul_window (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [logDistSq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have hCellCond := hl l hl'
      simp only [lo, upperWindow] at h1 h2 hCellCond
      have hMulPos := mul_pos hP.hEtaNonneg3 (by linarith [hP.routing_lower_bound] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.hEtaNonneg3, hP.routing_lower_bound]
      have := mul_le_mul_of_nonneg_left hle hP.hEtaNonneg3.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [identityIndicator_union_apply h hl' hμ, window_sum_apply_of_mem h.hDisjoint7 _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.routing_lower_bound]) (by linarith [hP.eta_lt_quarter])).le]
      simp only [windowIndicator, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [identityIndicator_union_eq_zero hμ, window_sum_apply_of_not_mem _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (WindowParameterBounds.window_indicator_moments (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end AuxiliaryTheory.CoordinateModels
