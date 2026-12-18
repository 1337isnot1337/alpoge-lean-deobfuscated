/- Reading edition
Defines window weights supported on the interval (1,p) with integrals against the
logarithmic measure, proves closure properties, and approximates such weights by
combinations of dyadic window indicators in squared distance.
-/

module
public import P.AuxiliaryBounds.G.GeneratedConeGramIdentities
import P.AuxiliaryBounds.D.DyadicWindowApproximation
import P.AuxiliaryBounds.L.LogarithmicArgumentRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
open _root_.AuxiliaryTheory
open PrimeCoordinates ProjectionDecomposition

def admissibleInterval (p : ℕ) : Set ℝ := Set.Ioo 1 p
def SupportedWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := isAdmissibleWeight p γ ∧ ∀ μ ∉ admissibleInterval p, γ μ = 0
def indicatorWeight (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def intervalIndicator (p : ℕ) : ℝ → ℝ≥0 := (admissibleInterval p).indicator 1
def weightInner (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p
def weightMass (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure p
def weightDistSq (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem SupportedWeight.topPath : SupportedWeight p 0 := ⟨ExpansionData2.admissible_zero, fun _ _ => rfl⟩
theorem SupportedWeight.add (h : SupportedWeight p γ) (h' : SupportedWeight p γ') : SupportedWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem SupportedWeight.smul (h : SupportedWeight p γ) (c : ℝ≥0) : SupportedWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem SupportedWeight.sub2 (h : SupportedWeight p γ) (h' : Measurable γ') : SupportedWeight p (γ - γ') :=
  ⟨h.1.sub2 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem SupportedWeight.sum2 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, SupportedWeight p (f i)) :
    SupportedWeight p (∑ i ∈ s, f i) :=
  ⟨ExpansionData2.admissible_sum fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem supportedWeight_indicator (h : isAdmissibleWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ admissibleInterval p) :
    SupportedWeight p (U.indicator γ) :=
  ⟨h.indicator3 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem supportedWeight_intervalIndicator : SupportedWeight p (intervalIndicator p) :=
  supportedWeight_indicator (U := admissibleInterval p) ExpansionData2.admissible_one measurableSet_Ioo le_rfl
theorem supportedWeight_window (h : joinShiftedUnit η l ⊆ admissibleInterval p) : SupportedWeight p (windowWeight η l) :=
  supportedWeight_indicator (U := joinShiftedUnit η l) ExpansionData2.admissible_one measurableSet_Ioo h
theorem supportedWeight_torusConjugate (hU : MeasurableSet U) (h : U ⊆ admissibleInterval p) : SupportedWeight p (indicatorWeight U) := supportedWeight_indicator isAdmissibleWeight.id2 hU h
theorem weightDistSq_eq_inner (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    weightDistSq p γ γ' = weightInner p γ γ + weightInner p γ' γ' - 2 * weightInner p γ γ' :=
  isAdmissibleWeight.integral_sub_sq_eq ProjectionDecomposition.log_measure_compl_Ico_eq_zero h h'
theorem weightInner_add_right (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' := by
  simp only [weightInner, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero)
    (by simpa using (hδ.mul h').integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero)
omit [Fact p.Prime] in
private theorem integrable_sub_sq (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure p) :=
  ((h.profile_mem_lp_two ProjectionDecomposition.log_measure_compl_Ico_eq_zero).sub (h'.profile_mem_lp_two ProjectionDecomposition.log_measure_compl_Ico_eq_zero)).integrable_sq
private theorem weightDist_triangle (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    weightDistSq p γ γ' ≤ 2 * weightDistSq p γ δ + 2 * weightDistSq p δ γ' := by
  have hIntegrableLeftDiff := (integrable_sub_sq h hδ).const_mul 2
  have hIntegrableRightDiff := (integrable_sub_sq hδ h').const_mul 2
  rw [weightDistSq, weightDistSq, weightDistSq, ← integral_const_mul, ← integral_const_mul, ← integral_add hIntegrableLeftDiff hIntegrableRightDiff]
  refine integral_mono (integrable_sub_sq h h') (hIntegrableLeftDiff.add hIntegrableRightDiff) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem exists_levels_of_short (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, PrimeCoordinates.WindowBounds p η l ∧ lo η l = a ∧ hi2 η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : hi2 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [hi2]; field_simp; ring
  exact ⟨_, _, orthogonal_of_window_bounds hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem exists_continuous_approx (h : SupportedWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ isAdmissibleWeight p g ∧ weightDistSq p γ ((admissibleInterval p).indicator g) ≤ ε := by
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
    show ((γ μ : ℝ) - ((admissibleInterval p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ admissibleInterval p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with hErrorNonneg19 | hErrorNonneg19
      · rw [Real.coe_toNNReal _ hErrorNonneg19]
      · rw [Real.toNNReal_of_nonpos hErrorNonneg19, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem exists_step_approx2 (hp : 7 ≤ p) (h : SupportedWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, PrimeCoordinates.WindowBounds p (η i) (l i) ∧ joinShiftedUnit (η i) (l i) ⊆ admissibleInterval p) ∧
      weightDistSq p γ (∑ i, c i • windowWeight (η i) (l i)) < ε := by
  obtain ⟨g, hGMeasurable, hg, hGApprox⟩ := exists_continuous_approx h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, hWindowApprox⟩ :=
    exists_cellDecomposition hp isOpen_Ioo subset_rfl hGMeasurable hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • windowWeight η (e i) = ∑ l ∈ Λ, g (lo η l) • windowWeight η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hLogDistSqLt : weightDistSq p ((admissibleInterval p).indicator g) (∑ l ∈ Λ, g (lo η l) • windowWeight η l) < ε / 4 := hWindowApprox
  have hS := ExpansionData2.admissible_sum fun l (_ : l ∈ Λ) => (is_admissible_weight_window_weight (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [weightDist_triangle (δ := (admissibleInterval p).indicator g) h.1 hS (hg.indicator3 measurableSet_Ioo)]
theorem exists_dyadic_approx2 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ admissibleInterval p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ ExpansionData2.SeparatedOrthogonalWindows p η Λ ∧ (∀ l ∈ Λ, joinShiftedUnit η l ⊆ U) ∧
      weightDistSq p (indicatorWeight U) (∑ l ∈ Λ, (lo η l).toNNReal • windowWeight η l) < ε :=
  exists_cellDecomposition hp hU h continuous_real_toNNReal isAdmissibleWeight.id2 hε
omit [Fact p.Prime] in
private theorem eq_sum_window_indicator {Λ : Finset ℝ} (h : ExpansionData2.SeparatedOrthogonalWindows p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ joinShiftedUnit η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowWeight η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hMuMemCell⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowWeight, Set.indicator_of_notMem fun h' =>
         e (ExpansionData2.eq_of_mem_both_windows h.hDisjoint7 hl' hl h' hMuMemCell)]]
    simp [windowWeight, hMuMemCell, on l hl μ hMuMemCell]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowWeight, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem torusConjugate_union_eq {Λ : Finset ℝ} (h : ExpansionData2.SeparatedOrthogonalWindows p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ joinShiftedUnit η l) :
    (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.one_le_l]) (by linarith [hP.hComponent9])
  rw [indicatorWeight, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem torusConjugate_eq_zero_of_not_mem {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ joinShiftedUnit η l) :
    indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ = 0 := by
  rw [indicatorWeight, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem integrable_pow_mul_window (n : ℕ) :
    Integrable (fun μ => μ ^ n * (windowWeight η l μ : ℝ)) (logMeasure p) := by
  have : (fun μ => μ ^ n * (windowWeight η l μ : ℝ)) = (joinShiftedUnit η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]
  rw [this]; exact (integrable_indicator_iff (s := joinShiftedUnit η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem dyadic_union_inner_mass_bound {Λ : Finset ℝ} (h : ExpansionData2.SeparatedOrthogonalWindows p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi2 η l ≤ lam) :
    weightInner p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) =
      ∑ l ∈ Λ, (hi2 η l ^ 2 - lo η l ^ 2) / 2 ∧
    weightMass p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) = ∑ l ∈ Λ, (hi2 η l - lo η l) ∧
    weightDistSq p (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowWeight η l) ≤
      (η * lam) ^ 2 * (Λ.card * logWindowWidth η) := by
  have hA (l : ℝ) := (is_admissible_weight_window_weight (p := p) η l).integrable2 ProjectionDecomposition.log_measure_compl_Ico_eq_zero
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := eq_sum_window_indicator (F := fun _ μ => μ ^ n) h
    (f := fun μ => (indicatorWeight (⋃ l ∈ Λ, joinShiftedUnit η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [torusConjugate_union_eq h hl hμ])
    (fun μ hμ => by simp [torusConjugate_eq_zero_of_not_mem hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (WindowBounds.integral_window_indicator (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => integrable_pow_mul_window 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (WindowBounds.integral_window_indicator (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using integrable_pow_mul_window (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [weightDistSq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have hCellCond := hl l hl'
      simp only [lo, hi2] at h1 h2 hCellCond
      have hMulPos := mul_pos hP.hEtaPos (by linarith [hP.one_le_l] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.hEtaPos, hP.one_le_l]
      have := mul_le_mul_of_nonneg_left hle hP.hEtaPos.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [torusConjugate_union_eq h hl' hμ, sum_smul_window_indicator_of_mem h.hDisjoint7 _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.one_le_l]) (by linarith [hP.hComponent9])).le]
      simp only [windowWeight, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [torusConjugate_eq_zero_of_not_mem hμ, sum_smul_window_indicator_eq_zero_off _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (WindowBounds.integral_window_indicator (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels
