/- Reading edition
Characterizes joint measures by upper rectangles, identifies their marginals and total
mass, and proves square integrability of both coordinate projections.
-/

module

public import P.Auxiliary.F.FiltrationJointMeasureAndDegree

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := ValuedLattice.strict.monotone h
theorem val_nonneg (a : L) : 0 ≤ val a := CompleteValuedLattice.val_bot (L := L) ▸ val_mono bot_le
theorem val_le_total (a : L) : val a ≤ mass2 L := val_mono le_top

instance (x y : Filtration2 L) : IsFiniteMeasure (jointMeasure x y) := (exists_joint_measure x y).choose_spec.1
instance (x : Filtration2 L) : IsFiniteMeasure x.extendedGroupLaw := by unfold extendedGroupLaw; infer_instance
theorem jointMeasure_Ici_prod_Ici (x y : Filtration2 L) (a b : ℝ) : (jointMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_joint_measure x y).choose_spec.2 a b

theorem tendsto_val_step_neg_nat (y : Filtration2 L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (mass2 L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ValuedLattice.up _ mono ⟨mass2 L, by rintro _ ⟨n, rfl⟩; exact val_le_total _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_val_inf_step_neg_nat (S : L) (y : Filtration2 L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - mass2 L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_val_step_neg_nat y).const_add (val S)).sub_const (mass2 L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_mono inf_le_left
  have := ValuedLattice.val_sup_add_val_inf2 S (y.step (-n))
  have := val_le_total (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem measure_ext_Ici_prod_Ici {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem jointMeasure_unique (x y : Filtration2 L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointMeasure x y = μ :=
  measure_ext_Ici_prod_Ici fun a b => by rw [jointMeasure_Ici_prod_Ici, h]

theorem jointMeasure_swap (x y : Filtration2 L) : jointMeasure y x = (jointMeasure x y).map Prod.swap :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointMeasure_Ici_prod_Ici, inf_comm]

private theorem tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem iUnion_Ici_neg_nat : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem monotone_Ici_neg_nat : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem jointMeasure_Ici_prod_univ (x y : Filtration2 L) (a : ℝ) : (jointMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_measureReal_iUnion (jointMeasure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (monotone_Ici_neg_nat h)
  rw [← prod_iUnion, iUnion_Ici_neg_nat] at lim
  simp only [jointMeasure_Ici_prod_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_inf_step_neg_nat _ y)

theorem jointMeasure_univ_prod_Ici (x y : Filtration2 L) (b : ℝ) : (jointMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [jointMeasure_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, jointMeasure_Ici_prod_univ]

private theorem map_fst_jointMeasure_Ici (x y : Filtration2 L) (a : ℝ) : ((jointMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, jointMeasure_Ici_prod_univ]

theorem distribution_Ici (x : Filtration2 L) (a : ℝ) : x.extendedGroupLaw.real (Ici a) = val (x.step a) := map_fst_jointMeasure_Ici x x a

theorem distribution_univ (x : Filtration2 L) : x.extendedGroupLaw.real univ = mass2 L := by
  have lim := tendsto_measureReal_iUnion x.extendedGroupLaw monotone_Ici_neg_nat
  rw [iUnion_Ici_neg_nat] at lim
  simp only [distribution_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_step_neg_nat x)

theorem compatible_group_law_unique (x : Filtration2 L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.extendedGroupLaw = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [distribution_Ici, h])

theorem map_fst_jointMeasure (x y : Filtration2 L) : (jointMeasure x y).map Prod.fst = x.extendedGroupLaw := (compatible_group_law_unique x (map_fst_jointMeasure_Ici x y)).symm

theorem map_snd_jointMeasure (x y : Filtration2 L) : (jointMeasure x y).map Prod.snd = y.extendedGroupLaw := by
  rw [jointMeasure_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_jointMeasure y x

theorem jointMeasure_univ (x y : Filtration2 L) : (jointMeasure x y).real univ = mass2 L := by
  rw [← distribution_univ x, ← map_fst_jointMeasure x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem distribution_Iio (x : Filtration2 L) (a : ℝ) : x.extendedGroupLaw.real (Iio a) = mass2 L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, distribution_univ, distribution_Ici]

private theorem lintegral_weighted_tail_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_two_of_lintegral_sq_lt_top {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem memLp_two_weighted_sum (x : Filtration2 L) : MemLp (fun a : ℝ => a) 2 x.extendedGroupLaw := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.extendedGroupLaw := by
    refine memLp_two_of_lintegral_sq_lt_top m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top x.valid3 fun t ht => ?_)
    rw [← distribution_Ici]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.extendedGroupLaw := by
    refine memLp_two_of_lintegral_sq_lt_top m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (mass2 L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.massEq
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_weighted_tail_lt_top int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← distribution_Iio, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem memLp_fst_jointMeasure (x y : Filtration2 L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointMeasure x y) := by
  have := memLp_two_weighted_sum x
  rw [← map_fst_jointMeasure x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem memLp_snd_jointMeasure (x y : Filtration2 L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointMeasure x y) := by
  have := memLp_two_weighted_sum y
  rw [← map_snd_jointMeasure x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end Filtration2

end AuxiliaryTheory
