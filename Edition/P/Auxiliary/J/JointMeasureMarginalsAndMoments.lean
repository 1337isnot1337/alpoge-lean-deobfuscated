/- Reading edition
Proves that the joint measure of two filtrations has the expected marginals, total mass
and symmetry, characterises measures by upper quadrant values, and shows coordinates are
square integrable.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.val_mono h
theorem val_nonneg (a : L) : 0 ≤ val a := CompleteValuedLattice.val_nonneg a
theorem val_le_total (a : L) : val a ≤ mass2 L := CompleteValuedLattice.val_le_total a

instance (x y : Filtration2 L) : IsFiniteMeasure (jointMeasure x y) := (exists_joint_measure x y).choose_spec.1
instance (x : Filtration2 L) : IsFiniteMeasure x.extendedGroupLaw := by unfold extendedGroupLaw; infer_instance

theorem jointMeasure_Ici_prod_Ici (x y : Filtration2 L) (a b : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_joint_measure x y).choose_spec.2 a b

private theorem iUnion_Ici_neg_nat : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendsto_val_step_neg_nat (y : Filtration2 L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (mass2 L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ CompleteValuedLattice.isLUB_val_iSup hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => val_mono (hm k)) h

theorem tendsto_val_inf_step_neg_nat (S : L) (y : Filtration2 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendsto_val_step_neg_nat y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (mass2 L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => val_mono le_sup_right) (fun _ => val_le_total _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [ValuedLattice.val_sup_add_val_inf2 S (y.step (-n))]

theorem measure_ext_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hIciCountablySpanning : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, iUnion_Ici_neg_nat⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hIciCountablySpanning hIciCountablySpanning, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotone_Ici_neg_nat monotone_Ici_neg_nat, iUnion_Ici_neg_nat, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem jointMeasure_unique (x y : Filtration2 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointMeasure x y = μ :=
  measure_ext_Ici_prod_Ici fun a b => (jointMeasure_Ici_prod_Ici x y a b).trans (h a b).symm

theorem jointMeasure_swap (x y : Filtration2 L) : jointMeasure y x = (jointMeasure x y).map Prod.swap :=
  jointMeasure_unique y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, jointMeasure_Ici_prod_Ici, inf_comm]

private theorem tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem jointMeasure_Ici_prod_univ (x y : Filtration2 L) (a : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := tendsto_measureReal_iUnion (jointMeasure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (monotone_Ici_neg_nat k)
  rw [← prod_iUnion, iUnion_Ici_neg_nat] at h
  exact tendsto_nhds_unique h
    ((tendsto_val_inf_step_neg_nat (x.step a) y).congr fun _ => (jointMeasure_Ici_prod_Ici x y a _).symm)

theorem jointMeasure_univ_prod_Ici (x y : Filtration2 L) (b : ℝ) :
    (jointMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [jointMeasure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, jointMeasure_Ici_prod_univ]

private theorem map_fst_jointMeasure_Ici (x y : Filtration2 L) (a : ℝ) :
    ((jointMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, jointMeasure_Ici_prod_univ]

private theorem map_snd_jointMeasure_Ici (x y : Filtration2 L) (b : ℝ) :
    ((jointMeasure x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, jointMeasure_univ_prod_Ici]

theorem distribution_Ici (x : Filtration2 L) (a : ℝ) : x.extendedGroupLaw.real (Ici a) = val (x.step a) := map_fst_jointMeasure_Ici x x a

theorem distribution_univ (x : Filtration2 L) : x.extendedGroupLaw.real univ = mass2 L := by
  have h := tendsto_measureReal_iUnion x.extendedGroupLaw monotone_Ici_neg_nat
  rw [iUnion_Ici_neg_nat] at h
  exact tendsto_nhds_unique h ((tendsto_val_step_neg_nat x).congr fun _ => (distribution_Ici x _).symm)

theorem extendedGroupLaw_eq_of_tail (x : Filtration2 L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.extendedGroupLaw = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, distribution_Ici, h]

theorem map_fst_jointMeasure (x y : Filtration2 L) : (jointMeasure x y).map Prod.fst = x.extendedGroupLaw :=
  (extendedGroupLaw_eq_of_tail x (map_fst_jointMeasure_Ici x y)).symm

theorem map_snd_jointMeasure (x y : Filtration2 L) : (jointMeasure x y).map Prod.snd = y.extendedGroupLaw :=
  (extendedGroupLaw_eq_of_tail y (map_snd_jointMeasure_Ici x y)).symm

theorem jointMeasure_univ (x y : Filtration2 L) : (jointMeasure x y).real univ = mass2 L := by
  rw [← distribution_univ x, ← map_fst_jointMeasure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem distribution_Iio (x : Filtration2 L) (a : ℝ) : x.extendedGroupLaw.real (Iio a) = mass2 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, distribution_univ, distribution_Ici]

private theorem lintegral_weighted_tail_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_two_of_lintegral_sq_lt_top {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem memLp_two_id2 (x : Filtration2 L) : MemLp (fun a : ℝ => a) 2 x.extendedGroupLaw := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.extendedGroupLaw := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine memLp_two_of_lintegral_sq_lt_top hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top x.stepCondition2 fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, distribution_Ici]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.extendedGroupLaw := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine memLp_two_of_lintegral_sq_lt_top hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (mass2 L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.massCondition
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, distribution_Iio]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem memLp_fst_jointMeasure (x y : Filtration2 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointMeasure x y) :=
  (map_fst_jointMeasure x y ▸ memLp_two_id2 x).comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_jointMeasure (x y : Filtration2 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointMeasure x y) :=
  (map_snd_jointMeasure x y ▸ memLp_two_id2 y).comp_of_map measurable_snd.aemeasurable

end Filtration2

end AuxiliaryTheory
