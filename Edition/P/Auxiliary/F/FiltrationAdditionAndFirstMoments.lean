/- Reading edition
Characterizes filtration addition using step inclusions and first moments, proves
associativity under a distributivity condition, and bounds first moments for unit mass.
-/

module

public import P.Auxiliary.O.OrderedFiltrationsAndSumDistributions
public import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_box_step_add (x y : Filtration2 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [box_step_eq_iSup_int]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_le_of_firstMoment_ge {x y : Filtration2 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mean2 ≤ x.mean2) :
    x = y :=
  eq_of_le_of_degree_ge h hm

theorem box_eq_of_step_and_firstMoment_le {x y z : Filtration2 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mean2 ≤ x.mean2 + y.mean2) : x ⊞₂ y = z :=
  eq_of_step_le_of_firstMoment_ge (sum_step_le h) (by rw [degree_box]; exact hm)

theorem box_assoc_of_inf_sup_distrib {x y z : Filtration2 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by simp only [degree_box]; linarith)
  rw [box_step_eq_iSup_int x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [box_step_eq_iSup_int]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [CompleteValuedLattice.inf_iSup_directed (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((inf_step_le_box_step_add y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem tendsto_val_step_atTop2 (y : Filtration2 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, CompleteValuedLattice.val_bot] using CompleteValuedLattice.tendsto_val_iInf y.anti

theorem isFiltration_of_val_bounds {L' J : Type*} [CompleteValuedLattice L'] [Fintype J] (y : J → Filtration2 L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, mass2 L - val (s a) ≤ ∑ j, (mass2 L' - val ((y j).step a))) : IsFiltration s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => ValuedLattice.val_mono (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ValuedLattice.eq_of_le_of_val_le (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (tendsto_val_step_left (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [ValuedLattice.val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine CompleteValuedLattice.eq_top_of_total_le (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => mass2 L - ∑ j, (mass2 L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => CompleteValuedLattice.tendsto_val_iSup (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, Filtration2.top] at h
      simpa [mass2] using (tendsto_const_nhds (x := mass2 L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := mass2 L')).sub (h j))
    · linarith [lo (-a), ValuedLattice.val_mono (le_iSup s (-a))]
  · refine CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => tendsto_val_step_atTop2 (y j)
    · exact (ValuedLattice.val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).stepCondition2)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (CompleteValuedLattice.val_nonneg _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).massCondition.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem firstMoment_eq_integral_val_step (x : Filtration2 L) :
    x.mean2 = ∫ a, (val (x.step a) - if a ≤ 0 then mass2 L else 0) := by
  simpa only [inner_indicator_top, top_inf_eq, mass2] using inner_indicator_eq_integral (⊤ : L) x

theorem abs_firstMoment_le_norm_of_mass_one (hm : mass2 L = 1) (x : Filtration2 L) : |x.mean2| ≤ norm2 x := by
  have h := abs_inner_le_norm_mul_norm (indicator2 (⊤ : L)) x
  rwa [inner_indicator_top, (pow_eq_one_iff_of_nonneg (a := norm2 (indicator2 (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((norm_indicator_sq ⊤).trans hm), one_mul] at h

end Filtration2
end AuxiliaryTheory
