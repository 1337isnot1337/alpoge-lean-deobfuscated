/- Reading edition
Defines admissible costs vanishing at ⊥ and ⊤ and their integrated cost on filtrations,
proving lower semicontinuity, truncation monotonicity, and approximation by finitely
valued filtrations via grid averaging.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open MetricCone Filtration2 ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

structure IsAdmissibleCost (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  hLowerSemicont2 : @LowerSemicontinuous L _ (ValuedLattice.metricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def UpperStack (ε : L → ℝ≥0∞) (x : Filtration2 L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lintegral_eq_tsum_grid_intervals {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem lintegral_ceil_grid_eq_tsum (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [lintegral_eq_tsum_grid_intervals hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ha
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  simp [hc, zsmul_eq_mul]
  ring_nf

theorem exists_grid_shift_lintegral_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  by_cases hI : ∫⁻ a, F a = ∞
  · exact ⟨0, hI ▸ le_top⟩
  by_contra! imported_bound_spec
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have hLIntegralFactor : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, lintegral_eq_tsum_grid_intervals hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  have hμ : volume.restrict (Ioc 0 δ) ≠ 0 := by simp [hδ]
  have := lintegral_strict_mono hμ hg.aemeasurable (by simp [ENNReal.mul_eq_top, hI])
    (ae_of_all _ fun θ => (imported_bound_spec θ).trans_eq (lintegral_ceil_grid_eq_tsum F hδ θ))
  simp [hLIntegralFactor, mul_comm] at this

namespace IsAdmissibleCost
variable (h : IsAdmissibleCost ε)
include h

theorem le_liminf_of_dist_tendsto_zero {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => ValuedLattice.dist2 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := ValuedLattice.metricSpace2 (L := L)
  exact (h.hLowerSemicont2.le_liminf T).trans (tendsto_iff_dist_tendsto_zero.2 lim).liminf_le_liminf_comp

theorem measurable_cost_step (x : Filtration2 L) : Measurable fun a => ε (x.step a) := by
  let _ := ValuedLattice.metricSpace2 (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have hD : D.Countable :=
    Antitone.countable_not_continuousAt fun _ _ hab => ValuedLattice.val_mono (x.anti hab)
  have key : S ⊆ interior S ∪ (S ∩ D) := by
    intro a ha
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    left
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.hLowerSemicont2 (x.step a) c ha)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show dist2 _ _ < r
    rw [Real.dist_eq, abs_lt] at hb
    rcases le_total a b with hab | hab
    · rw [valDist_of_le (x.anti hab)]; linarith [hb.1]
    · rw [valDist_comm, valDist_of_le (x.anti hab)]; linarith [hb.2]
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union (hD.mono inter_subset_right).measurableSet

theorem lowerSemicontinuous_filtration_cost : LowerSemicontinuous (UpperStack ε : Filtration2 L → ℝ≥0∞) := by
  intro x c hc
  by_contra! hNonzero
  obtain ⟨y, hy, hyc⟩ := Filter.exists_seq_forall_of_frequently hNonzero
  obtain ⟨k, -, hk⟩ := Filtration2.exists_subseq_step_dist_tendsto_zero hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => h.le_liminf_of_dist_tendsto_zero ha)).trans
    ((lintegral_liminf_le fun n => h.measurable_cost_step (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem filtration_cost_truncate_le (A : ℝ≥0) (x : Filtration2 L) : UpperStack ε (truncate2 A x) ≤ UpperStack ε x := by
  refine lintegral_mono fun a => ?_
  rw [step_truncate]
  split_ifs <;> simp [h.top, h.bot]

theorem exists_finite_range_approx_cost_le (x : Filtration2 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : Filtration2 L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ UpperStack ε y ≤ UpperStack ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_truncate x).eventually (gt_mem_nhds (half_pos hη))).exists
  set s := √(mass2 L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set δ := η / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := exists_grid_shift_lintegral_le (h.measurable_cost_step x) hδ
  refine ⟨(x.discretize δ θ hδ).truncate2 n, discretize_truncate_finite_range x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [step_truncate]
    split_ifs <;> simp [step_discretize]
  · have hlip : dist (x.truncate2 n) ((x.discretize δ θ hδ).truncate2 n) ≤ dist x (x.discretize δ θ hδ) := by
      simpa using (lipschitz_truncate (L := L) n).dist_le_mul x (x.discretize δ θ hδ)
    have : δ * (s + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.truncate2 n) ((x.discretize δ θ hδ).truncate2 n), dist_discretize_le (θ := θ) hδ x]
  · exact (h.filtration_cost_truncate_le _ _).trans (by simpa only [UpperStack, step_discretize] using hθ)

end IsAdmissibleCost
end FiltrationCost
end AuxiliaryTheory
