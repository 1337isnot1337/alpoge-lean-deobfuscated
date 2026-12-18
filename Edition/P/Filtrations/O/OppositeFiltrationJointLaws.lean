/- Reading edition
Characterizes IsOpposite x x' by jointMeasure x x' concentrating on p.1 + p.2 =
0. Deduces reflected laws of mass mass2 L, negated means, complementary step
relations, and invariance under reflected monotone maps of at most linear growth.
-/

module

public import P.Filtrations.I.IndicatorGramVariationalBounds
public import P.Auxiliary.O.OppositePairsAndCompatibleTranslations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Filtration2 L}

theorem isOpposite_iff_ae_add_eq_zero : IsOpposite x x' ↔ ∀ᵐ p ∂jointMeasure x x', p.1 + p.2 = 0 := by
  constructor
  · intro h
    have zero : ∀ᵐ a ∂(0 : Filtration2 L).marginalMeasure, a ∈ Icc (-0 : ℝ) 0 :=
      ae_mem_Icc_of_step_bounds (step_const_of_le (by simp)) fun a ha => step_const_of_lt ha
    rw [← h, distribution_box] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine normOf_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [norm_sq_eq_integral_sq, distribution_box, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])

theorem jointMeasure_eq_map_antidiagonal (h : IsOpposite x x') : jointMeasure x x' = x.marginalMeasure.map fun a => (a, -a) := by
  rw [← map_fst_jointMeasure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [isOpposite_iff_ae_add_eq_zero.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)

theorem law_eq_map_neg (h : IsOpposite x x') : x'.marginalMeasure = x.marginalMeasure.map Neg.neg := by
  rw [← map_snd_jointMeasure x x', jointMeasure_eq_map_antidiagonal h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem firstMoment_eq_neg (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := by
  rw [firstMoment, law_eq_map_neg h, integral_map (by fun_prop) (by fun_prop), integral_neg, firstMoment]

theorem val_inf_steps_eq_measure_Icc (h : IsOpposite x x') (a b : ℝ) : val (x.step a ⊓ x'.step (-b)) = x.marginalMeasure.real (Icc a b) := by
  rw [← jointMeasure_Ici_prod_Ici, jointMeasure_eq_map_antidiagonal h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]

theorem mass_le_add_val_opposite_steps (h : IsOpposite x x') (a : ℝ) : mass2 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have e : val (x'.step (-a)) = x.marginalMeasure.real (Iic a) := by
    rw [← distribution_Ici, law_eq_map_neg h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.marginalMeasure) (Iio_subset_Iic_self (a := a))
  rw [distribution_Iio] at this
  linarith

theorem inf_steps_eq_bot_of_measure_zero (h : IsOpposite x x') {a b : ℝ} (hab : x.marginalMeasure (Icc a b) = 0) : x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [val_inf_steps_eq_measure_Icc h, Measure.real, hab, ENNReal.toReal_zero])

private theorem val_sup_of_inf_eq_bot {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  rw [← ValuedLattice.val_sup_add_val_inf2, h, CompleteValuedLattice.val_bot, add_zero]

theorem isCompl_step_of_no_atom2 (h : IsOpposite x x') {a : ℝ} (ha : x.marginalMeasure {a} = 0) : IsCompl (x.step a) (x'.step (-a)) := by
  have hInfBot := inf_steps_eq_bot_of_measure_zero h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq hInfBot (CompleteValuedLattice.eq_top_of_total_le (by rw [val_sup_of_inf_eq_bot hInfBot]; exact mass_le_add_val_opposite_steps h a))

theorem isCompl_step_iSup_gt_neg (h : IsOpposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hInfBotLt : ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    inf_steps_eq_bot_of_measure_zero h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CompleteValuedLattice.eq_top_of_total_le ?_)
  · have : Nonempty (Ioi (-a)) := ⟨⟨-a + 1, by simp⟩⟩
    have dir : Directed (· ≤ ·) fun b : Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CompleteValuedLattice.inf_iSup_directed dir]
    exact iSup_eq_bot.2 fun b => by simpa using hInfBotLt (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine le_of_ae_le_of_tendsto_left (f := fun _ => mass2 L + val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendsto_val_step_left x a).const_add _)
    have h₁ := val_sup_of_inf_eq_bot (hInfBotLt c hc)
    have h₂ := val_mono (sup_le_sup_left
      (le_iSup₂ (f := fun b (_ : b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [mass_le_add_val_opposite_steps h c]

private theorem ae_exclusive_steps_of_isCompl {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet : (jointMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by rw [jointMeasure_Ici_prod_Ici, h.inf_eq_bot, CompleteValuedLattice.val_bot]
  have m₁ : MeasurableSet (Ici a ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂ : MeasurableSet ((univ : Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join : (jointMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := jointMeasure x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, jointMeasure_Ici_prod_univ, jointMeasure_univ_prod_Ici,
      ← val_sup_of_inf_eq_bot h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, jointMeasure_univ, mass2, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩

theorem opposite_of_dense_isCompl {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine isOpposite_iff_ae_add_eq_zero.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => ae_exclusive_steps_of_isCompl (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith

theorem isOpposite_comp_reflected (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := by
  have hMeasMap : Measurable fun p : ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [isOpposite_iff_ae_add_eq_zero, jointMeasure_comp, ae_map_iff hMeasMap.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [isOpposite_iff_ae_add_eq_zero.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]

theorem ae_law_singleton_zero (x : Filtration2 L) : ∀ᵐ a, x.marginalMeasure {a} = 0 := by
  have count : {a | 0 < x.marginalMeasure {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)

end AuxiliaryTheory.Filtration2.FiltrationGeometry
