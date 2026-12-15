/- Reading edition
Establishes bounds and positivity for logarithmic measure, constructs measurable
partitions with constant floors, and evaluates weighted indicator sums on disjoint sets.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.LogMeasurePartitions
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime]

theorem exists_finite_partition_constant_floors {T : Type} [Fintype T] {S : Set ℝ} (hS : MeasurableSet S) (g : T → ℝ → ℝ)
    (hg : ∀ t, Measurable (g t)) (hB : ∀ t, ∃ B : ℝ, ∀ μ ∈ S, |g t μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set ℝ), (∀ i, MeasurableSet (V i)) ∧
      Pairwise (Function.onFun Disjoint V) ∧ (⋃ i, V i) = S ∧ ∀ t i, ∃ z : ℤ, ∀ μ ∈ V i, ⌊g t μ⌋ = z := by
  classical
  choose B hB using hB
  let K : T → ℕ := fun t => ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance,
    fun σ => S ∩ ⋂ t, (fun μ => ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t}, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hS.inter (MeasurableSet.iInter fun t => (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _))
  · intro σ τ hNonzero
    rw [Function.onFun, Set.disjoint_left]
    intro μ h1 h2
    apply hNonzero
    funext t
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    apply Fin.ext
    omega
  · ext μ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, h⟩
      exact h.1
    · intro hμ
      have hlo : ∀ t, 0 ≤ ⌊g t μ⌋ + (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).1
        have h2 := Int.lt_floor_add_one (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (-(K t : ℝ)) < ⌊g t μ⌋ := by simp only [K]; push_cast; linarith
        have : -(K t : ℤ) < ⌊g t μ⌋ := by exact_mod_cast this
        omega
      have hhi : ∀ t, ⌊g t μ⌋ < (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).2
        have h2 := Int.floor_le (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (⌊g t μ⌋ : ℝ) < K t := by simp only [K]; push_cast; linarith
        exact_mod_cast this
      refine ⟨fun t => ⟨(⌊g t μ⌋ + K t).toNat, by have := hlo t; have := hhi t; omega⟩, hμ, ?_⟩
      refine Set.mem_iInter.2 fun t => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := hlo t
      omega
  · intro t σ
    refine ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ => ?_⟩
    have e := Set.mem_iInter.1 hμ.2 t
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e

omit [Fact p.Prime] in
theorem logMeasure_le_volume_inter (X : Set ℝ) (hX : MeasurableSet X) : logMeasure p X ≤ volume (X ∩ Set.Ico 1 (p : ℝ)) := by
  unfold logMeasure
  rw [withDensity_apply _ hX, Measure.restrict_restrict hX]
  calc ∫⁻ a in X ∩ Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in X ∩ Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' (hX.inter measurableSet_Ico) fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.2.1)
    _ = volume (X ∩ Set.Ico 1 (p : ℝ)) := setLIntegral_one _

omit [Fact p.Prime] in
theorem is_finite_measure2 : IsFiniteMeasure (logMeasure p) := by
  constructor
  refine lt_of_le_of_lt (logMeasure_le_volume_inter _ MeasurableSet.univ) ?_
  simp [Real.volume_Ico]

omit [Fact p.Prime] in
theorem logMeasure_real_univ_le : (logMeasure p).real Set.univ ≤ p := by
  refine ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) ?_
  refine (logMeasure_le_volume_inter _ MeasurableSet.univ).trans ?_
  rw [Set.univ_inter, Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [Fact p.Prime] in
theorem logMeasure_pos_of_open {U : Set ℝ} (hU : IsOpen U) (hNonzero : U.Nonempty) (hI : U ⊆ Set.Ioo 1 (p : ℝ)) :
    0 < logMeasure p U := by
  rw [pos_iff_ne_zero]
  intro h0
  unfold logMeasure at h0
  rw [withDensity_apply_eq_zero' (by fun_prop), Measure.restrict_apply' measurableSet_Ico] at h0
  have hsub : U ⊆ ({x | ENNReal.ofReal x⁻¹ ≠ 0} ∩ U) ∩ Set.Ico 1 (p : ℝ) := by
    intro x hx
    have hx1 := (hI hx).1
    have hx2 := (hI hx).2
    refine ⟨⟨?_, hx⟩, hx1.le, hx2⟩
    simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (by linarith)
  exact (hU.measure_pos volume hNonzero).ne' (measure_mono_null hsub h0)

omit [Fact p.Prime] in
theorem grading_degree_le_of_relation {U : Set ℝ} (hI : U ⊆ Set.Ioo 1 (p : ℝ)) (μ : ℝ) : indicatorWeight U μ ≤ (p : ℝ).toNNReal := by
  unfold indicatorWeight
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (hI h).2.le
  · rw [Set.indicator_of_notMem h]
    exact zero_le

theorem logInner_indicator_self_pos {U : Set ℝ} (hU : IsOpen U) (hNonzero : U.Nonempty) (hI : U ⊆ Set.Ioo 1 (p : ℝ)) :
    0 < logInner p (indicatorWeight U) (indicatorWeight U) := by
  have := is_finite_measure2 (p := p)
  have hm : Measurable (indicatorWeight U) := measurable_real_toNNReal.indicator hU.measurableSet
  unfold logInner
  rw [integral_pos_iff_support_of_nonneg (fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
  · refine lt_of_lt_of_le (logMeasure_pos_of_open hU hNonzero hI) (measure_mono ?_)
    intro x hx
    have hx1 := (hI hx).1
    simp only [Function.mem_support, ne_eq]
    have : indicatorWeight U x = x.toNNReal := by unfold indicatorWeight; exact Set.indicator_of_mem hx _
    rw [this]
    have : (0 : ℝ) < x := by linarith
    positivity
  · refine Integrable.mono' (integrable_const (((p : ℝ).toNNReal : ℝ) * ((p : ℝ).toNNReal : ℝ)))
      (hm.coe_nnreal_real.mul hm.coe_nnreal_real).aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    exact mul_le_mul (NNReal.coe_le_coe.2 (grading_degree_le_of_relation hI μ)) (NNReal.coe_le_coe.2 (grading_degree_le_of_relation hI μ))
      (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

theorem exists_disjoint_open_supersets {ι : Type} [Finite ι] (K : ι → Set ℝ) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (Function.onFun Disjoint K)) :
    ∃ W : ι → Set ℝ, (∀ i, IsOpen (W i) ∧ K i ⊆ W i) ∧ Pairwise (Function.onFun Disjoint W) := by
  classical
  have h : ∀ i j, ∃ A B : Set ℝ, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧ (i ≠ j → Disjoint A B) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.subset_univ _, Set.subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨A, B, hA, hB, hKA, hKB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨A, B, hA, hB, hKA, hKB, fun _ => hAB⟩
  choose A B hA hB hKA hKB hAB using h
  refine ⟨fun i => (⋂ j, A i j) ∩ ⋂ j, B j i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (isOpen_iInter_of_finite fun j => hA i j).inter (isOpen_iInter_of_finite fun j => hB j i)
  · exact Set.subset_inter (Set.subset_iInter fun j => hKA i j) (Set.subset_iInter fun j => hKB j i)
  · intro i j hij
    refine Disjoint.mono ?_ ?_ (hAB i j hij)
    · exact Set.inter_subset_left.trans (Set.iInter_subset _ j)
    · exact Set.inter_subset_right.trans (Set.iInter_subset _ i)

theorem sum_weighted_indicators_of_mem {ι : Type} [Fintype ι] {U : ι → Set ℝ} (hd : Pairwise (Function.onFun Disjoint U))
    (c : ι → ℝ≥0) {μ : ℝ} {k : ι} (hμ : μ ∈ U k) : ∑ l, c l * indicatorWeight (U l) μ = c k * μ.toNNReal := by
  rw [Finset.sum_eq_single k]
  · unfold indicatorWeight; rw [Set.indicator_of_mem hμ]
  · intro l _ hl
    have : μ ∉ U l := fun h => Set.disjoint_left.1 (hd hl) h hμ
    unfold indicatorWeight; rw [Set.indicator_of_notMem this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem sum_weighted_indicators_of_notMem {ι : Type} [Fintype ι] {U : ι → Set ℝ} (c : ι → ℝ≥0) {μ : ℝ}
    (hμ : ∀ k, μ ∉ U k) : ∑ l, c l * indicatorWeight (U l) μ = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold indicatorWeight; rw [Set.indicator_of_notMem (hμ l), mul_zero]

end ZetaTheory.LogMeasurePartitions
