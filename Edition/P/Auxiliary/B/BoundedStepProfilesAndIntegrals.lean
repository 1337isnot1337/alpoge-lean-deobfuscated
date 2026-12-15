/- Reading edition
Studies antitone lattice steps that reach top and bottom, proving closure under shifts,
meets and joins, integrability of the normalized value profile, and expressing relative
values and means as integrals.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {s s' : ℝ → L} {x y : Filtration2 L}

structure IsBoundedStep (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem SupportedIn.toBoundedStep {R : ℝ} (h : SupportedIn x R) : IsBoundedStep x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem boundedStep_of_finite_range (h : (range x.step).Finite) : IsBoundedStep x.step :=
  (exists_bound_of_finite_range h).choose_spec.toBoundedStep

theorem IsBoundedStep.exists_radius_bounds (h : IsBoundedStep s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem IsBoundedStep.sub2 (h : IsBoundedStep s) (c : ℝ) : IsBoundedStep fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem IsBoundedStep.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    IsBoundedStep fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.exists_radius_bounds
  obtain ⟨R', -, hl', hh'⟩ := h'.exists_radius_bounds
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem IsBoundedStep.inf2 (h : IsBoundedStep s) (h' : IsBoundedStep s') : IsBoundedStep fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem IsBoundedStep.sup2 (h : IsBoundedStep s) (h' : IsBoundedStep s') : IsBoundedStep fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def level2 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then mass2 L else 0

private theorem profile_eq_zero_outside_Icc {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : level2 s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [level2, hl a ha.le, show a < 0 by linarith, mass2]
  · simp [level2, hh a ha.le, CompleteValuedLattice.val_bot, show ¬a < 0 by linarith]

private theorem antitone_val_comp (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => val_mono (h hab)

theorem IsBoundedStep.integrable_profile (h : IsBoundedStep s) : Integrable (level2 s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.exists_radius_bounds
  have hm : Measurable (level2 s) :=
    (antitone_val_comp h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * mass2 L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, level2]
    split_ifs <;> constructor <;> linarith [CompleteValuedLattice.val_nonneg (s a), CompleteValuedLattice.val_le_total (s a)]
  · exact profile_eq_zero_outside_Icc hR hl hh ha

theorem rel_eq_profile_inf (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = level2 s a - level2 (fun a => s a ⊓ s' a) a := by
  simp [level2, rel]

theorem rel_eq_profile_sup (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = level2 (fun a => s a ⊔ s' a) a - level2 s' a := by
  simp [rel_eq_val_sup_sub, level2]

theorem IsBoundedStep.integrable_rel (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrable_profile.sub (h.inf2 h').integrable_profile).congr
    (ae_of_all _ fun a => (rel_eq_profile_inf s s' a).symm)

theorem IsBoundedStep.integral_rel_inf (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    ∫ a, rel (s a) (s' a) = (∫ a, level2 s a) - ∫ a, level2 (fun a => s a ⊓ s' a) a := by
  simp_rw [rel_eq_profile_inf s s']
  exact integral_sub h.integrable_profile (h.inf2 h').integrable_profile

theorem IsBoundedStep.integral_rel_sup (h : IsBoundedStep s) (h' : IsBoundedStep s') :
    ∫ a, rel (s a) (s' a) = (∫ a, level2 (fun a => s a ⊔ s' a) a) - ∫ a, level2 s' a := by
  simp_rw [rel_eq_profile_sup s s']
  exact integral_sub (h.sup2 h').integrable_profile h'.integrable_profile

theorem zero_bounded : SupportedIn (0 : Filtration2 L) 0 :=
  ⟨fun a ha => by simp [zero_step, show a ≤ 0 by linarith],
    fun a ha => by simp [zero_step, not_le.2 ha]⟩

theorem IsBoundedStep.state_comparison_of_same_subset (h : IsBoundedStep x.step) : x.mean2 = ∫ a, level2 x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.exists_radius_bounds
  have e := inner_eq_integral_of_step_bounds hR (hl _ le_rfl) (fun a ha => hh a ha.le) (indicator2 ⊤)
  simp only [inner_indicator_indicator, inf_top_eq, degree_indicator] at e
  rw [inner_comm, indicator_top, inner_const_left, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then mass2 L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then mass2 L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [CompleteValuedLattice.total_nonneg (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then mass2 L else 0) = R * mass2 L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then mass2 L else 0) = (Iio 0).indicator fun _ => mass2 L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => profile_eq_zero_outside_Icc hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold level2
  rw [intervalIntegral.integral_sub (antitone_val_comp x.anti).intervalIntegrable hc, hi, mass2]
  ring

theorem integral_profile_zero : ∫ a, level2 (0 : Filtration2 L).step a = 0 := by
  rw [← zero_bounded.toBoundedStep.state_comparison_of_same_subset, first_moment_eq_zero2]

theorem IsBoundedStep.integrableOn_pair (hx : IsBoundedStep x.step) (hy : IsBoundedStep y.step) :
    IntegrableOn (shiftOverlap x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.exists_radius_bounds
  obtain ⟨R', -, hl', -⟩ := hy.exists_radius_bounds
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrable_rel (hy.sub2 r)
  have anti : Antitone (shiftOverlap x y) := fun r r' hr => by
    unfold shiftOverlap
    exact integral_mono (hint r') (hint r) fun a => rel_anti_right _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), shiftOverlap x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem ae_locally_const (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := exists_finite_step_representation hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem dense_finite_range : Dense {y : Filtration2 L | (range y.step).Finite} :=
  dense_finite_step_range

theorem finite_range_shift (hx : (range x.step).Finite) (c : ℝ) : (range (x.translate2 c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (step_translate x c a).symm⟩)

theorem finite_range_zero : (range (0 : Filtration2 L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [zero_step]; split_ifs <;> simp)

theorem finite_range_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul' x]
    exact finite_range_zero
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (smul_step_of_ne_zero ht x a).symm⟩)

theorem isometry_shift (c : ℝ) : Isometry fun x : Filtration2 L => x.translate2 c :=
  Isometry.of_dist_eq fun x y => dist_translate_translate x y c

theorem continuous_degree : Continuous (mean2 : Filtration2 L → ℝ) :=
  (continuous_inner2.comp ((continuous_const (y := (const 1 : Filtration2 L))).prodMk continuous_id)).congr
    fun x => by simp [inner_const_left]

theorem truncation_zero : (0 : Filtration2 L).center2 = 0 := by
  rw [Filtration2.center2, first_moment_eq_zero2, neg_zero, translate_zero]

theorem truncation_smul (t : ℝ≥0) (x : Filtration2 L) : (t • x).center2 = t • x.center2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', truncation_zero]
  · ext a
    simp only [Filtration2.center2, step_translate, degree_smul, smul_step_of_ne_zero ht]
    congr 1
    field_simp

end Filtration2
end AuxiliaryTheory
