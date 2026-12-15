/- Reading edition
Proves properties of filtrations bounded by a radius, including truncation, box sums, and
discretization with finite range, and expresses gram pairings against indicators as
integrals of step valuations.
-/

module

public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2

namespace IsBoundedBy
variable {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} {R R' : ℝ}

theorem step_eq_top_of_le_neg (h : IsBoundedBy x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem of_radius_le (h : IsBoundedBy x R) (hR : R ≤ R') : IsBoundedBy x R' :=
  ⟨h.step_eq_top_of_le_neg (by linarith), fun a ha => h.2 a (by linarith)⟩

theorem nonneg2 (h : IsBoundedBy x R) (hm : mass2 L = 1) : 0 ≤ R := by
  by_contra! hR
  have : mass2 L = 0 := by rw [mass2, ← h.1, h.2 (-R) (by linarith), CompleteValuedLattice.val_bot]
  linarith

theorem truncate2 (A : ℝ≥0) (x : Filtration2 L) : IsBoundedBy (x.truncate2 A) A := by
  refine ⟨by simp [step_truncate], fun a ha => ?_⟩
  simp [step_truncate, not_le.2 ha, show ¬a ≤ -A by linarith [A.coe_nonneg]]

theorem box_same_radius (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) : IsBoundedBy (x ⊞₂ y) (2 * R) := by
  simp only [IsBoundedBy, box_eq_sum, step_sum]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc => ?_), fun c hc => eq_bot_iff.2 ?_⟩
  · have e := hy.step_eq_top_of_le_neg (a := c + R) (by linarith [mem_Iio.1 hc])
    exact le_iSup_of_le (-R) (by simp [hx.1, e])
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a => ?_)
    rcases le_or_gt a R with ha | ha
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
    · rw [hx.2 a ha, bot_inf_eq]

private theorem le_grid_ceil {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  simpa using (div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))

private theorem mul_ceil_div_lt_add {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : 0 + δ * ⌈(a - 0) / δ⌉ < a + δ := by
  have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  simpa using this

theorem _root_.AuxiliaryTheory.PrimeCoordinates.discretize_step_le {δ : ℝ} (hδ : 0 < δ) (x : Filtration2 L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a :=
  x.anti (le_grid_ceil hδ a)

theorem discretize (h : IsBoundedBy x R) {δ : ℝ} (hδ : 0 < δ) : IsBoundedBy (x.discretize δ 0 hδ) (R + δ) := by
  simp only [IsBoundedBy, step_discretize]
  exact ⟨h.step_eq_top_of_le_neg (by linarith [mul_ceil_div_lt_add hδ (-(R + δ))]),
    fun a ha => h.2 _ (by linarith [le_grid_ceil hδ a])⟩

theorem finite_range_discretize (h : IsBoundedBy x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_discretize]
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.step_eq_top_of_le_neg h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · have := (div_lt_iff₀ hδ).2 (by linarith : -R < ⌈(a - 0) / δ⌉ * δ)
    linarith
  · have := (le_div_iff₀ hδ).2 (by linarith : ⌈(a - 0) / δ⌉ * δ ≤ R)
    linarith

theorem inner_indicator_add_eq_step_sum (h : IsBoundedBy x R) (hR : 0 ≤ R) (S : L) :
    pairing2 x (indicator2 S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  rw [inner_eq_integral_of_step_bounds hR h.1 h.2, degree_indicator]
  simp only [inner_indicator_indicator]
  ring

end IsBoundedBy

variable {L : Type*} [CompleteValuedLattice L]

theorem intervalIntegrable_val_step_inf (x : Filtration2 L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ValuedLattice.val_mono3 (inf_le_inf_right S (x.anti h))

theorem intervalIntegrable_val_step (x : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => ValuedLattice.val_mono3 (x.anti h)

theorem box_step_mono {x x' y y' : Filtration2 L} (hx : ∀ a, x.step a ≤ x'.step a)
    (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) : (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  simp only [box_eq_sum, step_sum]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx a) (hy _)

theorem integral_val_step_sub_le_dist {x y : Filtration2 L} {R : ℝ} (hm : mass2 L = 1) (hR : 0 ≤ R)
    (hx : IsBoundedBy x R) (hy : IsBoundedBy y R) :
    ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have hn : norm2 (indicator2 (⊤ : L)) ≤ 1 := by
    nlinarith [(dist_nonneg : 0 ≤ norm2 (indicator2 (⊤ : L))), (norm_indicator_sq (⊤ : L)).trans hm]
  have key := inner_sub_le_norm_mul_dist (indicator2 (⊤ : L)) y x
  rw [inner_comm, inner_comm _ x, hy.inner_indicator_add_eq_step_sum hR, hx.inner_indicator_add_eq_step_sum hR] at key
  simp only [inf_top_eq] at key
  rw [intervalIntegral.integral_sub (intervalIntegrable_val_step y _ _)
    (intervalIntegrable_val_step x _ _)]
  nlinarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := y) (y := x))]

theorem tendsto_truncate (x : Filtration2 L) : Tendsto (fun n : ℕ => x.truncate2 n) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h2 : Tendsto (fun n : ℕ => dist x (x.truncate2 n) ^ 2) atTop (𝓝 0) := by
    simp only [dist_truncate_sq, NNReal.coe_natCast]
    have hb (n : ℕ) (a : ℝ) : ‖max (|a| - n) 0 ^ 2‖ ≤ a ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by simp) (abs_nonneg a)) 2
    have hl (a : ℝ) : Tendsto (fun n : ℕ => max (|a| - n) 0 ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|a|⌉₊).mono fun n hn => ?_)
      simp [max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))]
    simpa using tendsto_integral_of_dominated_convergence (fun a => a ^ 2)
      (fun n => (by fun_prop : Continuous fun a : ℝ => max (|a| - n) 0 ^ 2).aestronglyMeasurable)
      (memLp_two_id2 x).integrable_sq (fun n => ae_of_all _ (hb n)) (ae_of_all _ hl)
  simpa [dist_comm x, Real.sqrt_sq_eq_abs] using h2.sqrt

theorem continuous_gram {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : Continuous (pairing2 x) := by
  unfold MetricCone.pairing2 MetricCone.norm2
  fun_prop

private theorem gram_indicator_step_eq_integral (x : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) x = ∫ s, (Ici a).indicator (fun s => s) s ∂x.extendedGroupLaw := by
  rw [inner_indicator_step_eq_integral, jointMeasure_self, integral_map (by fun_prop) (Measurable.ite
    (measurableSet_le measurable_const measurable_fst) measurable_snd
    measurable_const).aestronglyMeasurable]
  simp [indicator]

theorem mul_val_step_le_gram_indicator (x : Filtration2 L) (a : ℝ) :
    a * val (x.step a) ≤ pairing2 (indicator2 (x.step a)) x := by
  rw [gram_indicator_step_eq_integral, ← distribution_Ici, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Ici]
  exact integral_mono ((integrable_const a).indicator measurableSet_Ici)
    (((memLp_two_id2 x).integrable one_le_two).indicator measurableSet_Ici)
    fun s => indicator_le_indicator' fun hs => hs

theorem gram_top_sub_gram_step_le (x : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 ⊤) x - pairing2 (indicator2 (x.step a)) x ≤ a * (mass2 L - val (x.step a)) := by
  have hi := (memLp_two_id2 x).integrable one_le_two
  rw [indicator_top, inner_const_left, one_mul, mean2, gram_indicator_step_eq_integral,
    ← integral_sub hi (hi.indicator measurableSet_Ici), ← distribution_Iio, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const a measurableSet_Iio]
  refine integral_mono (hi.sub (hi.indicator measurableSet_Ici))
    ((integrable_const a).indicator measurableSet_Iio) fun s => ?_
  by_cases h : a ≤ s
  · simp [indicator, h, not_lt.2 h]
  · simp [indicator, h, (not_le.1 h).le, not_le.1 h]

end AuxiliaryTheory.PrimeCoordinates
