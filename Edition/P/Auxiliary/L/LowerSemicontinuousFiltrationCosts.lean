/- Reading edition
Defines filtrationCost by integrating ε along a filtration. If ε is lower
semicontinuous and vanishes at ⊥ and ⊤, Fatou’s lemma gives lower semicontinuity of
the cost, and shifted grids yield finite-range approximations without increasing it.
-/

module

public import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L]

structure IsAdmissibleCost (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  hLowerSemicont : @LowerSemicontinuous L _ (ValuedLattice.toMetricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def filtrationCost (ε : L → ℝ≥0∞) (x : Filtration2 L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lintegral_eq_tsum_grid_intervals {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem exists_grid_shift_lintegral_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have hLintegral : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [lintegral_eq_tsum_grid_intervals hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have hMeasurable : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (hMeasurable k).aemeasurable, lintegral_eq_tsum_grid_intervals hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have hVolume : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (hVolume ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum hMeasurable).aemeasurable
  rw [setLAverage_eq, mean, hVolume, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (hLintegral θ).trans_le hθ⟩

namespace IsAdmissibleCost
variable (h : IsAdmissibleCost ε)
include h

theorem le_liminf_of_dist_tendsto_zero {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => ValuedLattice.dist2 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := ValuedLattice.toMetricSpace2 (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.hLowerSemicont T c hc)).mono fun _ => le_of_lt)

theorem measurable_cost_step (x : Filtration2 L) : Measurable fun a => ε (x.step a) := by
  let _ := ValuedLattice.toMetricSpace2 (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => val_mono (x.anti e)
  refine h.hLowerSemicont.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = ValuedLattice.dist2 _ _
  rcases le_total a b with e | e
  · rw [ValuedLattice.valDist_of_le (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem lowerSemicontinuous_filtration_cost : LowerSemicontinuous (filtrationCost ε : Filtration2 L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := exists_subseq_step_dist_tendsto_zero lim
  calc filtrationCost ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.le_liminf_of_dist_tendsto_zero ha)
    _ ≤ liminf (fun n => filtrationCost ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable_cost_step _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem filtration_cost_truncate_le (A : ℝ≥0) (x : Filtration2 L) : filtrationCost ε (truncate2 A x) ≤ filtrationCost ε x := lintegral_mono fun a => by
  simp only [step_truncate]
  split_ifs <;> simp [h.bot, h.top]

theorem exists_finite_range_approx_cost_le (x : Filtration2 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : Filtration2 L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ filtrationCost ε y ≤ filtrationCost ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_truncate x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(mass2 L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(mass2 L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := exists_grid_shift_lintegral_le (h.measurable_cost_step x) hδ
  refine ⟨(x.discretize _ θ hδ).truncate2 n, discretize_truncate_finite_range x θ hδ n, fun a => ?_, ?_, (h.filtration_cost_truncate_le _ _).trans hθ⟩
  · rw [step_truncate]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.truncate2 n) ((x.discretize _ θ hδ).truncate2 n)
  have h₂ := (lipschitz_truncate (L := L) n).dist_le_mul x (x.discretize _ θ hδ)
  have h₃ := dist_discretize_le (θ := θ) hδ x
  have h₄ : η / 2 / (√(mass2 L) + 1) * √(mass2 L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end IsAdmissibleCost
end FiltrationCost
end AuxiliaryTheory
