/- Reading edition
Proves IsBoundedBy stability under ⊞₂, discretize, and truncate2, the integral
formula for pairing2 x (indicator2 S), and a dist bound on step integrals when mass2
L = 1. Via tendsto_truncate, proves two general step-indicator pairing bounds.
-/

module

public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
public import P.Auxiliary.F.FiltrationMomentsAndIndicators
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2

namespace IsBoundedBy
variable {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} {R R' : ℝ}

theorem step_eq_top_of_le_neg (h : IsBoundedBy x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem of_radius_le (h : IsBoundedBy x R) (hR : R ≤ R') : IsBoundedBy x R' :=
  ⟨h.step_eq_top_of_le_neg (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem nonneg2 (h : IsBoundedBy x R) (hm : mass2 L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [mass2, h₁, CompleteValuedLattice.val_bot] at hm
  exact zero_ne_one hm

theorem truncate2 (A : ℝ≥0) (x : Filtration2 L) : IsBoundedBy (x.truncate2 A) A :=
  ⟨by simp [step_truncate], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [step_truncate, this, ha.not_ge]⟩

theorem box_same_radius (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) : IsBoundedBy (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [box_step_eq_iInf_iSup_inf, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.step_eq_top_of_le_neg (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [box_step_eq_iInf_iSup_inf, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem le_grid_ceil {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.AuxiliaryTheory.PrimeCoordinates.discretize_step_le {δ : ℝ} (hδ : 0 < δ) (x : Filtration2 L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := x.anti (le_grid_ceil hδ a)

theorem discretize (h : IsBoundedBy x R) {δ : ℝ} (hδ : 0 < δ) : IsBoundedBy (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨h.step_eq_top_of_le_neg ?_, fun a ha => le_bot_iff.1 ((discretize_step_le hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem finite_range_discretize (h : IsBoundedBy x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.discretize δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_discretize]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.step_eq_top_of_le_neg (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem inner_indicator_eq_integral_sub (h : IsBoundedBy x R) (hR : 0 ≤ R) (S : L) :
    pairing2 x (indicator2 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [inner_eq_integral_of_step_bounds hR h.1 h.2, firstMoment_indicator, inner_indicator_indicator]
  ring

end IsBoundedBy

variable {L : Type*} [CompleteValuedLattice L]

theorem intervalIntegrable_val_step_inf (x : Filtration2 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ValuedLattice.val_mono (inf_le_inf_right S (x.anti h))

theorem intervalIntegrable_val_step (x : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ValuedLattice.val_mono (x.anti h)

theorem box_step_mono {x x' y y' : Filtration2 L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [box_step_eq_iInf_iSup_inf, box_step_eq_iInf_iSup_inf]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem integral_val_step_sub_le_dist {x y : Filtration2 L} {R : ℝ} (hm : mass2 L = 1) (hR : 0 ≤ R) (hx : IsBoundedBy x R)
    (hy : IsBoundedBy y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := inner_sub_le_norm_mul_dist (indicator2 (⊤ : L)) y x
  have hn : norm2 (indicator2 (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (normOf_nonneg _) zero_le_one, norm_indicator_sq, one_pow, ← hm, mass2]
  rw [hn, one_mul, inner_comm _ y, inner_comm _ x, hx.inner_indicator_eq_integral_sub hR, hy.inner_indicator_eq_integral_sub hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (intervalIntegrable_val_step y _ _) (intervalIntegrable_val_step x _ _)]
  linarith

theorem tendsto_truncate (x : Filtration2 L) : Tendsto (fun n : ℕ => x.truncate2 n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.marginalMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.marginalMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLp_two_id2 x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← dist_truncate_sq, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem continuous_gram {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : Continuous (pairing2 x) := by
  unfold pairing2 norm2
  fun_prop

private theorem step_truncate_of_abs_lt (x : Filtration2 L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.truncate2 A).step a = x.step a := by
  rw [abs_lt] at h
  rw [step_truncate, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem integral_val_inf_endpoint_step (y : Filtration2 L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem mul_val_step_le_gram_indicator (x : Filtration2 L) (a : ℝ) : a * val (x.step a) ≤ pairing2 (indicator2 (x.step a)) x := by
  refine ge_of_tendsto (((continuous_gram _).tendsto x).comp (tendsto_truncate x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate2 n
  have hy : IsBoundedBy y n := IsBoundedBy.truncate2 n x
  have e : x.step a = y.step a := (step_truncate_of_abs_lt x (by simpa using hn)).symm
  have h₁ := integral_val_inf_endpoint_step y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => val_nonneg _
  rw [Function.comp, inner_comm, e, hy.inner_indicator_eq_integral_sub n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_val_step_inf y _ _ a) (intervalIntegrable_val_step_inf y _ a _)]
  linarith

theorem gram_top_sub_gram_step_le (x : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 ⊤) x - pairing2 (indicator2 (x.step a)) x ≤ a * (mass2 L - val (x.step a)) := by
  refine le_of_tendsto ((((continuous_gram _).sub (continuous_gram _)).tendsto x).comp (tendsto_truncate x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate2 n
  have hy : IsBoundedBy y n := IsBoundedBy.truncate2 n x
  have e : x.step a = y.step a := (step_truncate_of_abs_lt x (by simpa using hn)).symm
  have h₁ := integral_val_inf_endpoint_step y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * mass2 L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (intervalIntegrable_val_step_inf y ⊤ _ _)
      (intervalIntegrable_const (c := mass2 L)) fun _ _ => val_le_total _
  rw [Function.comp, Pi.sub_apply, inner_comm, inner_comm _ y, e, hy.inner_indicator_eq_integral_sub n.cast_nonneg, hy.inner_indicator_eq_integral_sub n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_val_step_inf y ⊤ _ a) (intervalIntegrable_val_step_inf y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_val_step_inf y (y.step a) _ a) (intervalIntegrable_val_step_inf y (y.step a) a _)]
  change _ - n * mass2 L - _ ≤ _
  linarith

end AuxiliaryTheory.PrimeCoordinates
