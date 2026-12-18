/- Reading edition
Derives integral formulas for filtration inner products from the joint measure and uses
left continuity to transfer additivity to every step indicator.
-/

module

public import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def signedStep (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signedStep_eq_indicator_sub (s : ℝ) : signedStep s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signedStep (s a : ℝ) : |signedStep s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_one_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_one_Ioc (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_signed_indicator (s : ℝ) : Integrable (signedStep s) := by
  rw [signedStep_eq_indicator_sub]; exact (integrable_indicator_one_Ioc _ _).sub (integrable_indicator_one_Ioc _ _)

private theorem integral_signedStep (s : ℝ) : ∫ a, signedStep s a = s := by
  rw [signedStep_eq_indicator_sub, integral_sub (integrable_indicator_one_Ioc _ _) (integrable_indicator_one_Ioc _ _), integral_indicator_one_Ioc, integral_indicator_one_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep (s : ℝ) : ∫ a, |signedStep s a| = |s| := by
  simp only [abs_signedStep]
  rw [integral_add (integrable_indicator_one_Ioc _ _) (integrable_indicator_one_Ioc _ _), integral_indicator_one_Ioc, integral_indicator_one_Ioc, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_weighted_signed_indicator (x y : Filtration2 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  have hMeasurable : Measurable fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_signed_indicator p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_signedStep]
  simpa only [abs_mul] using (integrable_fst_mul_snd x y).abs

private theorem inner_step_sub_eq_joint_integral (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, signedStep p.1 a * p.2 ∂jointMeasure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [inner_indicator_step_eq_integral, firstMoment_eq_integral_snd x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h])

theorem integrable_centered_inner_step (x y : Filtration2 L) :
    Integrable fun a => pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 := by
  simp only [inner_step_sub_eq_joint_integral]
  exact (integrable_weighted_signed_indicator x y).integral_prod_right

theorem inner_eq_integral_centered_step (x y : Filtration2 L) : pairing2 x y = ∫ a, (pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  simp only [inner_step_sub_eq_joint_integral]
  rw [← integral_integral_swap (integrable_weighted_signed_indicator x y), inner_eq_integral_mul]
  simp only [integral_mul_const, integral_signedStep]

theorem integrable_centered_val_inf_step (S : L) (x : Filtration2 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner_indicator_indicator, firstMoment_indicator, inf_comm S] using integrable_centered_inner_step x (indicator2 S)

theorem inner_indicator_eq_integral (S : L) (x : Filtration2 L) :
    pairing2 (indicator2 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [inner_indicator_indicator, firstMoment_indicator, inf_comm S, inner_comm x] using inner_eq_integral_centered_step x (indicator2 S)

theorem dist_indicator_sq (S T : L) : dist (indicator2 S) (indicator2 T) ^ 2 = ValuedLattice.dist2 S T := by
  rw [dist_sq_eq_norm_sq_sub_inner, norm_indicator_sq, norm_indicator_sq, inner_indicator_indicator, ValuedLattice.dist_eq_val_sub_two_inf]

theorem tendsto_val_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.marginalMeasure) (a := -a) (s := fun r => Ici (-r))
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

private theorem eq_zero_of_ae_zero_of_left_cont {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNonzero
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNonzero b hb) ae
  simp [hl.not_ge] at this

theorem inner_step_add_of_inner_add {V y z : Filtration2 L} (h : pairing2 V (y ⊞₂ z) = pairing2 V y + pairing2 V z) (a : ℝ) :
    pairing2 (indicator2 (V.step a)) (y ⊞₂ z) = pairing2 (indicator2 (V.step a)) y + pairing2 (indicator2 (V.step a)) z := by
  obtain ⟨stepIntegrand, hStepIntegrand⟩ : ∃ stepIntegrand : Filtration2 L → ℝ → ℝ,
      ∀ w b, stepIntegrand w b = pairing2 (indicator2 (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (stepIntegrand w) := fun w => funext (hStepIntegrand w) ▸ integrable_centered_inner_step V w
  have eq : ∀ w, ∫ b, stepIntegrand w b = pairing2 V w := fun w => by simp only [hStepIntegrand, ← inner_eq_integral_centered_step]
  have split : ∀ b, stepIntegrand (y ⊞₂ z) b - (stepIntegrand y b + stepIntegrand z b) =
      pairing2 (indicator2 (V.step b)) (y ⊞₂ z) - (pairing2 (indicator2 (V.step b)) y + pairing2 (indicator2 (V.step b)) z) := fun b => by
    simp only [hStepIntegrand, firstMoment_box]
    split_ifs <;> ring
  have hSumIntegrable : Integrable fun b => stepIntegrand y b + stepIntegrand z b := (int y).add (int z)
  have zero : ∫ b, (stepIntegrand (y ⊞₂ z) b - (stepIntegrand y b + stepIntegrand z b)) = 0 := by
    rw [integral_sub (int _) hSumIntegrable, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have hDiffIntegrable : Integrable fun b => stepIntegrand (y ⊞₂ z) b - (stepIntegrand y b + stepIntegrand z b) := (int _).sub hSumIntegrable
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (inner_add_le_inner_box _ y z)).trans_eq (split b).symm) hDiffIntegrable).1 zero
  have cont : ∀ w : Filtration2 L, Tendsto (fun b => pairing2 (indicator2 (V.step b)) w) (𝓝[<] a) (𝓝 (pairing2 (indicator2 (V.step a)) w)) :=
    fun w => ((continuous_inner2.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_indicator_step_left V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_cont ae ((cont _).sub ((cont y).add (cont z))))

end Filtration2
end AuxiliaryTheory
