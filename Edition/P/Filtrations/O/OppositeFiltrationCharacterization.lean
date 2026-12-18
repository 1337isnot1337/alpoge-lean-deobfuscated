/- Reading edition
Characterizes opposite filtrations by almost-sure vanishing of p1 + p2 under their joint
measure, and derives negated laws, complementary step pairs at atomless levels, and
stability under admissible reparametrizations.
-/

module

public import P.Filtrations.I.IndicatorPairingSubmodularity
public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Filtration2 L}

theorem isOpposite_iff_ae_add_eq_zero : IsOpposite x x' ↔ ∀ᵐ p ∂jointMeasure x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (jointMeasure x x') :=
    ((memLp_fst_jointMeasure x x').add (memLp_snd_jointMeasure x x')).integrable_sq
  rw [IsOpposite, ← normOf_eq_zero, ← pow_eq_zero_iff two_ne_zero, norm_sq_eq_integral_sq, distribution_box,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem jointMeasure_eq_map_antidiagonal (h : IsOpposite x x') : jointMeasure x x' = x.extendedGroupLaw.map fun a => (a, -a) := by
  rw [← map_fst_jointMeasure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [isOpposite_iff_ae_add_eq_zero.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem law_eq_map_neg (h : IsOpposite x x') : x'.extendedGroupLaw = x.extendedGroupLaw.map Neg.neg := by
  rw [← map_snd_jointMeasure x x', jointMeasure_eq_map_antidiagonal h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem firstMoment_eq_neg (h : IsOpposite x x') : x'.mean2 = -x.mean2 := by
  rw [degree_eq_integral_snd x x', degree_eq_integral_fst x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [isOpposite_iff_ae_add_eq_zero.1 h] with p hp; linarith)

theorem val_inf_steps_eq_measure_Icc (h : IsOpposite x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.extendedGroupLaw.real (Icc a b) := by
  rw [← jointMeasure_Ici_prod_Ici, jointMeasure_eq_map_antidiagonal h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem mass_le_add_val_opposite_steps (h : IsOpposite x x') (a : ℝ) : mass2 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.extendedGroupLaw.real (Iic a) := by
    rw [← distribution_Ici, law_eq_map_neg h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [distribution_Iio x a, measureReal_mono (μ := x.extendedGroupLaw) (Iio_subset_Iic_self (a := a))]

theorem inf_steps_eq_bot_of_measure_zero (h : IsOpposite x x') {a b : ℝ} (hab : x.extendedGroupLaw (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [val_inf_steps_eq_measure_Icc h, measureReal_def, hab]; simp)

private theorem val_sup_of_inf_eq_bot {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, CompleteValuedLattice.val_bot] using ValuedLattice.val_sup_add_val_inf2 S T

theorem isCompl_step_of_no_atom2 (h : IsOpposite x x') {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := inf_steps_eq_bot_of_measure_zero h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (CompleteValuedLattice.eq_top_of_total_le ((mass_le_add_val_opposite_steps h a).trans (val_sup_of_inf_eq_bot hd).ge))

private def strictUpperIndicator (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem admissible_strict_threshold (c : ℝ) : MonotoneWithLinearGrowth (strictUpperIndicator c) where
  mono b d _ := by
    unfold strictUpperIndicator
    split_ifs <;> linarith
  linear_growth := ⟨1, fun b => by
    unfold strictUpperIndicator
    split_ifs <;> simp
    positivity⟩

private theorem one_le_strict_threshold_iff {c b : ℝ} : 1 ≤ strictUpperIndicator c b ↔ c < b := by
  unfold strictUpperIndicator
  split_ifs <;> simp [*]

private theorem frobenius_data_id : MonotoneWithLinearGrowth (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem isCompl_step_iSup_gt_neg (h : IsOpposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := admissible_strict_threshold (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [step_comp, one_le_strict_threshold_iff]
  have key := jointMeasure_comp id _ frobenius_data_id hl x x'
  rw [comp_id2, jointMeasure_eq_map_antidiagonal h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.extendedGroupLaw.real (Iio a) := by
    rw [← hT, ← jointMeasure_univ_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [one_le_strict_threshold_iff]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← jointMeasure_Ici_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.extendedGroupLaw)
    ext
    simp [one_le_strict_threshold_iff]
  have hd := CompleteValuedLattice.eq_bot_of_val_nonpos hinf.le
  refine IsCompl.of_eq hd (CompleteValuedLattice.eq_top_of_total_le ?_)
  rw [val_sup_of_inf_eq_bot hd, hT']
  linarith [distribution_Iio x a]

private theorem ae_exclusive_steps_of_isCompl {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (jointMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [jointMeasure_Ici_prod_Ici, h.inf_eq_bot, CompleteValuedLattice.val_bot]
  have hu := measureReal_union_add_inter (μ := jointMeasure x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, jointMeasure_Ici_prod_univ, jointMeasure_univ_prod_Ici] at hu
  have hc : (jointMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), jointMeasure_univ]
    linarith [h.sup_eq_top ▸ val_sup_of_inf_eq_bot h.inf_eq_bot, show val (⊤ : L) = mass2 L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem opposite_of_dense_isCompl {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := by
  obtain ⟨t, htSubset, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [isOpposite_iff_ae_add_eq_zero]
  filter_upwards [ae_all_iff.2 fun a : t => ae_exclusive_steps_of_isCompl (h a (htSubset a.2))] with p hp
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem isOpposite_comp_reflected (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := by
  have hPhiMeas := hφ.mono.measurable
  have hPhiMeasurable := hφ'.mono.measurable
  rw [isOpposite_iff_ae_add_eq_zero, jointMeasure_comp,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [isOpposite_iff_ae_add_eq_zero.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem ae_law_singleton_zero (x : Filtration2 L) : ∀ᵐ a, x.extendedGroupLaw {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.extendedGroupLaw {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end AuxiliaryTheory.Filtration2.FiltrationGeometry
