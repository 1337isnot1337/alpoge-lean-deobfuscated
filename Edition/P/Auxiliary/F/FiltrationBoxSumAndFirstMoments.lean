/- Reading edition
Characterizes x ⊞₂ y via step inclusions and first moments, proves associativity under
finite-sup/inf distributivity, gives a valuation-domination filtration criterion, and
shows the step integral and norm2 bound (when mass2 L = 1) for the first moment.
-/

module

public import P.Auxiliary.F.FiltrationDistributionRigidity
public import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_box_step_add (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [box_step_eq_iInf_iSup_inf]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_le_of_firstMoment_ge {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  ext a
  exact ValuedLattice.eq_of_le_of_val_le (h a) (by rw [← distribution_Ici, ← distribution_Ici, distribution_eq_of_step_le_of_moment_ge h hm])

theorem box_eq_of_step_and_firstMoment_le {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : x ⊞₂ y = z :=
  eq_of_step_le_of_firstMoment_ge (sum_step_le h) (by rwa [firstMoment_box])

theorem box_assoc_of_inf_sup_distrib {x y z : Filtration2 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_step_and_firstMoment_le (fun s t => ?_) (by simp only [firstMoment_box, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [box_step_eq_iInf_iSup_inf]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CompleteValuedLattice.inf_iSup_directed (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := inf_step_le_box_step_add y z (c - t - a) t
  have h₃ := inf_step_le_box_step_add x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_val_step_atTop2 (y : Filtration2 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CompleteValuedLattice.tendsto_val_iInf y.anti
  rwa [y.bot, CompleteValuedLattice.val_bot] at this

theorem isFiltration_of_val_bounds {L' J : Type*} [CompleteValuedLattice L'] [Fintype J] (y : J → Filtration2 L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, mass2 L - val (s a) ≤ ∑ j, (mass2 L' - val ((y j).step a))) : IsFiltration s := by
  have hValAntitone : Antitone fun a => val (s a) := fun a b h => val_mono (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step_left (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CompleteValuedLattice.eq_top_of_total_le ?_
    have lim : Tendsto (fun n : ℕ => mass2 L - ∑ j, (mass2 L' - val ((y j).step (-n)))) atTop (𝓝 (mass2 L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_val_step_neg_nat (y j)).const_sub (mass2 L')).const_sub (mass2 L)
    refine le_of_tendsto' lim fun n => ?_
    have := val_mono (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CompleteValuedLattice.eq_bot_of_val_nonpos ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_val_step_atTop2 (y j)
    exact ge_of_tendsto' lim fun a => (val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).posTailIntegrable)
      (measurable_id.mul hValAntitone.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (val_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).negTailIntegrable).neg
      (measurable_id.mul (measurable_const.sub hValAntitone.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (val_le_total _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem firstMoment_eq_integral_val_step (x : Filtration2 L) : x.firstMoment = ∫ a, (val (x.step a) - if a ≤ 0 then mass2 L else 0) := by
  simpa [indicator_top, inner_const_left, mass2] using inner_indicator_eq_integral ⊤ x

theorem abs_firstMoment_le_norm_of_mass_one (hm : mass2 L = 1) (x : Filtration2 L) : |x.firstMoment| ≤ norm2 x := by
  have h := abs_inner_le_norm_mul_norm (indicator2 (⊤ : L)) x
  have h₁ : norm2 (indicator2 (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (normOf_nonneg _) zero_le_one).1 (by rw [norm_indicator_sq, one_pow]; exact hm)
  rwa [h₁, indicator_top, inner_const_left, one_mul, one_mul] at h

end Filtration2
end AuxiliaryTheory
