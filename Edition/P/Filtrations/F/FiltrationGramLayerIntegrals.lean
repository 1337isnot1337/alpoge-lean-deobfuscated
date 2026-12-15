/- Reading edition
Uses signed interval indicators to express Gram pairings as integrals over filtration
steps and establishes left continuity and comparison principles for these integrands.
-/

module

public import P.Auxiliary.F.FiltrationMomentsAndIndicators
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def cut2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signed_tail_eq_indicator_sub (s : ℝ) : cut2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [cut2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signed_tail_eq_indicator_add (s a : ℝ) : |cut2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [cut2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_one_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_one_Ioc (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_signed_indicator (s : ℝ) : Integrable (cut2 s) := by
  rw [signed_tail_eq_indicator_sub]; exact (integrable_indicator_one_Ioc _ _).sub (integrable_indicator_one_Ioc _ _)

private theorem integral_pos_part_Ioi_zero (s : ℝ) : ∫ a, cut2 s a = s := by
  rw [signed_tail_eq_indicator_sub, integral_sub (integrable_indicator_one_Ioc _ _) (integrable_indicator_one_Ioc _ _), integral_indicator_one_Ioc, integral_indicator_one_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signed_tail (s : ℝ) : ∫ a, |cut2 s a| = |s| := by
  simp only [abs_signed_tail_eq_indicator_add]
  rw [integral_add (integrable_indicator_one_Ioc _ _) (integrable_indicator_one_Ioc _ _), integral_indicator_one_Ioc, integral_indicator_one_Ioc, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_weighted_signed_indicator (x y : Filtration2 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => cut2 q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  have hMeasurable : Measurable fun q : (ℝ × ℝ) × ℝ => cut2 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_signed_indicator p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_signed_tail]
  simpa only [abs_mul] using (integrable_fst_mul_snd x y).abs

private theorem inner_step_sub_eq_joint_integral (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y - (if a ≤ 0 then y.mean2 else 0) = ∫ p, cut2 p.1 a * p.2 ∂jointMeasure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [inner_indicator_step_eq_integral, degree_eq_integral_snd x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [cut2, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [cut2, h])

theorem integrable_centered_inner_step (x y : Filtration2 L) :
    Integrable fun a => pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0 := by
  simp only [inner_step_sub_eq_joint_integral]
  exact (integrable_weighted_signed_indicator x y).integral_prod_right

theorem inner_eq_integral_centered_step (x y : Filtration2 L) : pairing2 x y = ∫ a, (pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0) := by
  simp only [inner_step_sub_eq_joint_integral]
  rw [← integral_integral_swap (integrable_weighted_signed_indicator x y), inner_eq_integral_mul]
  simp only [integral_mul_const, integral_pos_part_Ioi_zero]

theorem integrable_centered_val_inf_step (S : L) (x : Filtration2 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner_indicator_indicator, degree_indicator, inf_comm S] using integrable_centered_inner_step x (indicator2 S)

theorem inner_indicator_eq_integral (S : L) (x : Filtration2 L) :
    pairing2 (indicator2 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [inner_indicator_indicator, degree_indicator, inf_comm S, inner_comm x] using inner_eq_integral_centered_step x (indicator2 S)

theorem dist_indicator_sq (S T : L) : dist (indicator2 S) (indicator2 T) ^ 2 = ValuedLattice.dist2 S T := by
  rw [dist_sq_eq_norm_sq_sub_inner, norm_indicator_sq, norm_indicator_sq, inner_indicator_indicator, ValuedLattice.dist_eq_val_sub_two_inf]

theorem tendsto_val_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.extendedGroupLaw) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← distribution_Ici, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_indicator_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => indicator2 (x.step b)) (𝓝[<] a) (𝓝 (indicator2 (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ValuedLattice.valDist_of_le (x.anti (le_of_lt hb)), ValuedLattice.valDist_comm, ← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

theorem tendsto_gram_indicator_step_left (x y : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => pairing2 (indicator2 (x.step b)) y) (𝓝[<] a) (𝓝 (pairing2 (indicator2 (x.step a)) y)) :=
  ((continuous_inner2.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_indicator_step_left x a)

theorem tendsto_val_inf_step_left (S : L) (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [inner_indicator_indicator, inf_comm S] using tendsto_gram_indicator_step_left x (indicator2 S) a

theorem le_of_ae_le_of_tendsto_left {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_of_ae_eq_of_tendsto_left {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_of_tendsto_left (ae.mono fun _ h _ => h.le) hf hg) (le_of_ae_le_of_tendsto_left (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_ae_le_integral_ge {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem integratedDegree_eq_integral_of_int {deg : L → ℝ} {x : Filtration2 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem inner_indicator_top (x : Filtration2 L) : pairing2 (indicator2 ⊤) x = x.mean2 := by rw [indicator_top, inner_const_left, one_mul]

theorem inner_eq_indicator_extension (z x : Filtration2 L) : pairing2 z x = integratedDegree (fun S => pairing2 (indicator2 S) x) z := by
  rw [integratedDegree_eq_integral_of_int] <;> simp only [inner_indicator_top]
  exacts [inner_eq_integral_centered_step z x, integrable_centered_inner_step z x]

end AuxiliaryTheory.Filtration2.FiltrationGeometry
