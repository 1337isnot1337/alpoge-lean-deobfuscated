/- Reading edition
Shows how the joint measure of two filtrations changes under translation and indicator
maps, expressing first moments and Gram pairings as integrals and computing these
quantities for indicator and constant filtrations.
-/

module

public import P.Auxiliary.J.JointMeasureMarginalsAndMoments
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem jointMeasure_translate_translate (x y : Filtration2 L) (c d : ℝ) :
    jointMeasure (x.translate2 c) (y.translate2 d) = (jointMeasure x y).map fun p => (p.1 + c, p.2 + d) := by
  apply jointMeasure_unique; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    step_translate, step_translate, ← jointMeasure_Ici_prod_Ici]
  congr 1; ext p; simp [Prod.le_def]

theorem jointMeasure_translate_left (x y : Filtration2 L) (c : ℝ) :
    jointMeasure (x.translate2 c) y = (jointMeasure x y).map fun p => (p.1 + c, p.2) := by
  simpa only [translate_zero, add_zero] using jointMeasure_translate_translate x y c 0

private theorem measurable_ite_le_fst (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem jointMeasure_indicator_step_left (x y : Filtration2 L) (a : ℝ) :
    jointMeasure (indicator2 (x.step a)) y = (jointMeasure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply jointMeasure_unique; intro s b
  rw [map_measureReal_apply ((measurable_ite_le_fst a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), step_indicator]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← jointMeasure_univ_prod_Ici x y b]; congr 1
  on_goal 2 => rw [← jointMeasure_Ici_prod_Ici]; congr 1
  on_goal 3 => rw [bot_inf_eq, CompleteValuedLattice.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem degree_eq_integral_fst (x y : Filtration2 L) : x.mean2 = ∫ p, p.1 ∂jointMeasure x y := by
  rw [mean2, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem degree_eq_integral_snd (x y : Filtration2 L) : y.mean2 = ∫ p, p.2 ∂jointMeasure x y := by
  rw [mean2, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable (by norm_num)
theorem integrable_snd (x y : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.2) (jointMeasure x y) :=
  (memLp_snd_jointMeasure x y).integrable (by norm_num)
theorem integrable_fst_mul_snd (x y : Filtration2 L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem inner_translate_left (x y : Filtration2 L) (c : ℝ) : pairing2 (x.translate2 c) y = pairing2 x y + c * y.mean2 := by
  rw [inner_eq_integral_mul, inner_eq_integral_mul, jointMeasure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul c),
    integral_const_mul, ← degree_eq_integral_snd x]

theorem inner_translate_right (x y : Filtration2 L) (c : ℝ) : pairing2 x (y.translate2 c) = pairing2 x y + c * x.mean2 := by
  rw [inner_comm, inner_translate_left, inner_comm]

theorem zero_translate (c : ℝ) : (0 : Filtration2 L).translate2 c = const c :=
  Filtration2.ext (funext fun a => by simp only [step_translate, zero_step, step_const, sub_nonpos])

theorem inner_const_left (c : ℝ) (y : Filtration2 L) : pairing2 (const c) y = c * y.mean2 := by
  rw [← zero_translate, inner_translate_left, gram_zero_left4, zero_add]

theorem degree_translate (x : Filtration2 L) (c : ℝ) : (x.translate2 c).mean2 = x.mean2 + c * mass2 L := by
  rw [degree_eq_integral_fst _ x, jointMeasure_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_fst x x) (integrable_const c), jointMeasure_univ, ← degree_eq_integral_fst, mul_comm]

theorem ae_mem_Icc_of_step_bounds {x : Filtration2 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.extendedGroupLaw, a ∈ Icc (-R) R := by
  have hlo : x.extendedGroupLaw (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, distribution_Iio, h₁]; simp [mass2]
  have hTailZero : ∀ a > R, x.extendedGroupLaw (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, distribution_Ici, h₂ a ha, CompleteValuedLattice.val_bot]
  have hhi : x.extendedGroupLaw (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => hTailZero (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem degree_smul (t : ℝ≥0) (x : Filtration2 L) : (t • x).mean2 = t * x.mean2 := by
  rw [smul_eq_actOn, degree_eq_integral_fst _ (scale_transfer_props 1 x), jointMeasure_scale, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← degree_eq_integral_fst]

theorem inner_indicator_step_eq_integral (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂jointMeasure x y := by
  rw [inner_eq_integral_mul, jointMeasure_indicator_step_left, integral_map
    ((measurable_ite_le_fst a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_indicator_one (S : L) : (indicator2 S).step 1 = S :=
  step_indicator_of_pos_le_one S one_pos le_rfl

theorem inner_indicator_steps (x y : Filtration2 L) (a b : ℝ) :
    pairing2 (indicator2 (x.step a)) (indicator2 (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [inner_indicator_step_eq_integral, jointMeasure_swap (indicator2 (y.step b)) x, jointMeasure_indicator_step_left,
    integral_map measurable_swap.aemeasurable
      (by exact (measurable_ite_le_fst a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurable_ite_le_fst b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurable_ite_le_fst a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← jointMeasure_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem inner_indicator_indicator (S T : L) : pairing2 (indicator2 S) (indicator2 T) = val (S ⊓ T) := by
  simpa only [step_indicator_one] using inner_indicator_steps (indicator2 S) (indicator2 T) 1 1

theorem indicator_top : indicator2 (⊤ : L) = const 1 :=
  Filtration2.ext (funext fun a => by
    rw [step_indicator, step_const]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem indicator_bot : indicator2 (⊥ : L) = 0 :=
  Filtration2.ext (funext fun a => by rw [step_indicator, zero_step]; split_ifs <;> rfl)

theorem degree_indicator (S : L) : (indicator2 S).mean2 = val S := by
  rw [← one_mul (indicator2 S).mean2, ← inner_const_left, ← indicator_top, inner_indicator_indicator, top_inf_eq]

theorem first_moment_eq_zero2 : (0 : Filtration2 L).mean2 = 0 := by rw [← indicator_bot, degree_indicator, CompleteValuedLattice.val_bot]

theorem firstMoment_const (c : ℝ) : (const c : Filtration2 L).mean2 = c * mass2 L := by
  rw [← zero_translate, degree_translate, first_moment_eq_zero2, zero_add]

theorem norm_indicator_sq (S : L) : norm2 (indicator2 S) ^ 2 = val S := by
  rw [← inner_self, inner_indicator_indicator, inf_idem]

theorem norm_sq_eq_integral_sq (x : Filtration2 L) : norm2 x ^ 2 = ∫ a, a ^ 2 ∂x.extendedGroupLaw := by
  rw [← inner_self, inner_eq_integral_mul, jointMeasure_self, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem distribution_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (x : Filtration2 L) :
    (map2 f hWitness ht x).extendedGroupLaw = x.extendedGroupLaw :=
  extendedGroupLaw_eq_of_tail _ fun a => by rw [distribution_Ici, step_map, hWitness]

theorem degree_map2 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (x : Filtration2 L) :
    (map2 f hWitness ht x).mean2 = x.mean2 := by
  simp only [mean2, distribution_map]

theorem dist_map_of_preserves_inf {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : Filtration2 L) : dist (map2 f hWitness ht x) (map2 f hWitness ht y) = dist x y := by
  have hl : jointMeasure (map2 f hWitness ht x) (map2 f hWitness ht y) = jointMeasure x y :=
    jointMeasure_unique _ _ fun a b => by rw [jointMeasure_Ici_prod_Ici, step_map, step_map, ← hi, hWitness]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, hl]

theorem dist_translate_translate (x y : Filtration2 L) (c : ℝ) : dist (x.translate2 c) (y.translate2 c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, jointMeasure_translate_translate,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem norm_sq_le_of_step_bounds {x : Filtration2 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    norm2 x ^ 2 ≤ R ^ 2 * mass2 L := by
  rw [norm_sq_eq_integral_sq]
  calc ∫ a, a ^ 2 ∂x.extendedGroupLaw ≤ ∫ _, R ^ 2 ∂x.extendedGroupLaw :=
        integral_mono_ae (memLp_two_id2 x).integrable_sq (integrable_const _)
          ((ae_mem_Icc_of_step_bounds h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * mass2 L := by rw [integral_const, distribution_univ, smul_eq_mul, mul_comm]

private theorem integrable_indicator_le_jointMeasure (x y : Filtration2 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (jointMeasure x y)) := by
  refine Integrable.mono' (((integrable_snd x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem intervalIntegrable_inner_indicator (x y : Filtration2 L) (a b : ℝ) :
    IntervalIntegrable (fun c => pairing2 (indicator2 (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [inner_indicator_step_eq_integral]
  exact (integrable_indicator_le_jointMeasure x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem inner_eq_integral_of_step_bounds {x : Filtration2 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : Filtration2 L) : pairing2 x y = -R * y.mean2 + ∫ a in -R..R, pairing2 (indicator2 (x.step a)) y := by
  have hae : ∀ᵐ p ∂jointMeasure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointMeasure]; exact ae_mem_Icc_of_step_bounds h₁ h₂)
  have hStepIntegral : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [inner_indicator_step_eq_integral]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (integrable_indicator_le_jointMeasure x y (-R) R), integral_congr_ae (hae.mono fun p hp => hStepIntegral p hp),
    integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul R),
    integral_const_mul, ← degree_eq_integral_snd, inner_eq_integral_mul]
  ring

end Filtration2

end AuxiliaryTheory
