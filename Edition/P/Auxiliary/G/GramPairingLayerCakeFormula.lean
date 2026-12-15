/- Reading edition
Expresses the pairing of two filtrations as an integral over levels of indicator pairings
minus a constant correction, computes squared distance between indicator filtrations, and
proves left continuity of steps in value.
-/

module

public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def signedStep (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signed_indicator_and_abs_apply (s a : ℝ) :
    signedStep s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |signedStep s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [signedStep, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrable_indicator_one_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_signed_indicator_and_abs (s : ℝ) : ∫ a, signedStep s a = s ∧ ∫ a, |signedStep s a| = |s| := by
  simp only [↓(signed_indicator_and_abs_apply _ _).2, (signed_indicator_and_abs_apply _ _).1,
    integral_sub (integrable_indicator_one_Ioc 0 s) (integrable_indicator_one_Ioc s 0),
    integral_add (integrable_indicator_one_Ioc 0 s) (integrable_indicator_one_Ioc s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_weighted_signed_indicator (x y : Filtration2 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => signedStep q.1.1 q.2 * q.1.2) ((jointMeasure x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_indicator_one_Ioc 0 p.1).sub (integrable_indicator_one_Ioc p.1 0)).congr
      (.of_forall fun a => (signed_indicator_and_abs_apply _ a).1.symm)).mul_const p.2
  refine (integrable_fst_mul_snd x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (integral_signed_indicator_and_abs _).2]

private theorem inner_step_sub_eq_joint_integral (x y : Filtration2 L) (a : ℝ) :
    pairing2 (indicator2 (x.step a)) y - (if a ≤ 0 then y.mean2 else 0) = ∫ p, signedStep p.1 a * p.2 ∂jointMeasure x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointMeasure x y) :=
    (integrable_snd x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [inner_indicator_step_eq_integral]
  split_ifs with h
  on_goal 1 => rw [degree_eq_integral_snd x y, ← integral_sub hi (integrable_snd x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [signedStep, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrable_centered_inner_step (x y : Filtration2 L) :
    Integrable fun a => pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0 :=
  (integrable_weighted_signed_indicator x y).integral_prod_right.congr (.of_forall fun a => (inner_step_sub_eq_joint_integral x y a).symm)

theorem inner_eq_integral_centered_step (x y : Filtration2 L) :
    pairing2 x y = ∫ a, (pairing2 (indicator2 (x.step a)) y - if a ≤ 0 then y.mean2 else 0) := by
  simp only [inner_step_sub_eq_joint_integral, inner_eq_integral_mul x y]
  rw [← integral_integral_swap (integrable_weighted_signed_indicator x y)]
  simp only [integral_mul_const, (integral_signed_indicator_and_abs _).1]

theorem integrable_centered_val_inf_step (S : L) (x : Filtration2 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner_indicator_indicator, degree_indicator, inf_comm] using integrable_centered_inner_step x (indicator2 S)

theorem inner_indicator_eq_integral (S : L) (x : Filtration2 L) :
    pairing2 (indicator2 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [MetricCone.inner_comm, inner_eq_integral_centered_step]
  simp only [inner_indicator_indicator, degree_indicator, inf_comm]

theorem dist_indicator_sq (S T : L) : dist (indicator2 S) (indicator2 T) ^ 2 = ValuedLattice.dist2 S T := by
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, norm_indicator_sq, norm_indicator_sq, inner_indicator_indicator, ValuedLattice.dist_eq_val_sub_two_inf]

theorem tendsto_val_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have hDirected := CompleteValuedLattice.isGLB_val_iInf (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at hDirected
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (ValuedLattice.val_mono (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := hDirected.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (ValuedLattice.val_mono (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_indicator_step_left (x : Filtration2 L) (a : ℝ) :
    Tendsto (fun b => indicator2 (x.step b)) (𝓝[<] a) (𝓝 (indicator2 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← ValuedLattice.valDist_of_le (x.anti hb.le), ValuedLattice.valDist_comm, ← dist_indicator_sq, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_ae_zero_of_left_cont {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem inner_step_add_of_inner_add {V y z : Filtration2 L} (h : pairing2 V (y ⊞₂ z) = pairing2 V y + pairing2 V z) (a : ℝ) :
    pairing2 (indicator2 (V.step a)) (y ⊞₂ z) = pairing2 (indicator2 (V.step a)) y + pairing2 (indicator2 (V.step a)) z := by
  have hy := integrable_centered_inner_step V y
  have hz := integrable_centered_inner_step V z
  have hyz := integrable_centered_inner_step V (y ⊞₂ z)
  have e (b : ℝ) : (pairing2 (indicator2 (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).mean2 else 0) -
      ((pairing2 (indicator2 (V.step b)) y - if b ≤ 0 then y.mean2 else 0) +
        (pairing2 (indicator2 (V.step b)) z - if b ≤ 0 then z.mean2 else 0)) =
      pairing2 (indicator2 (V.step b)) (y ⊞₂ z) - (pairing2 (indicator2 (V.step b)) y + pairing2 (indicator2 (V.step b)) z) := by
    simp only [degree_box]; split_ifs <;> ring
  refine sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_cont ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (MetricCone.inner_box_left_of_compatible _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← inner_eq_integral_centered_step, ← inner_eq_integral_centered_step, ← inner_eq_integral_centered_step, h, sub_self])
  have hGramTendstoLeft (w : Filtration2 L) :
      Tendsto (fun b => pairing2 (indicator2 (V.step b)) w) (𝓝[<] a) (𝓝 (pairing2 (indicator2 (V.step a)) w)) := by
    simp only [MetricCone.inner_comm _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (MetricCone.abs_inner_sub_le_norm_mul_dist w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_indicator_step_left V a)).const_mul (norm2 w)
  exact (hGramTendstoLeft _).sub ((hGramTendstoLeft y).add (hGramTendstoLeft z))

end Filtration2
end AuxiliaryTheory
