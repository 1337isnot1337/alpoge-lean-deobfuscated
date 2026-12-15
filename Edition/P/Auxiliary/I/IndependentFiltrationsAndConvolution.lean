/- Reading edition
Defines independence of valued sublattices, derives convolution identities for joint
filtration measures, and proves squared distances add under normalization and a first
moment condition.
-/

module
public import P.Auxiliary.F.FiltrationRectangleRepresentation
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone ValuedLattice Filtration2

private theorem forall_le_inv_succ_iff_nonpos {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem exists_rat_pair_below_of_lt_add {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem jointMeasure_union_Ici_eq_val_sup {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) (a b : ℝ) :
    (jointMeasure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := jointMeasure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, jointMeasure_Ici_prod_Ici, jointMeasure_Ici_prod_univ, jointMeasure_univ_prod_Ici] at e
  linarith [ValuedLattice.val_sup_add_val_inf2 (x.step a) (y.step b)]

private theorem rel_inf_add_rel_sup_le {L : Type*} [CompleteValuedLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := ValuedLattice.val_sup_add_val_inf2 (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [ValuedLattice.rel, inf_assoc]
  linarith [ValuedLattice.val_mono le]

theorem real_le_iInter_of_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurable_coe_real : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurable_coe_real n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem real_iUnion_le_of_finset {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem measure_eq_of_marginals_and_corners {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have hMeasureEq2 (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine Filtration2.measure_ext_Ici_prod_Ici fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert real_le_iInter_of_le (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, forall_le_inv_succ_iff_nonpos, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have hMuUnionAddInter := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have hNuUnionAddInter := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at hMuUnionAddInter hNuUnionAddInter
    linarith [m1 c, hMeasureEq2 c']
  · convert real_le_iInter_of_le (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      forall_le_inv_succ_iff_nonpos, sub_nonpos]

structure IndependentPair {L : Type*} [CompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace IndependentPair
variable {L : Type*} [CompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : IndependentPair 𝒜 ℬ)
include h

theorem sup_inf_le_of_independent {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := ValuedLattice.val_sup_add_val_inf2 (U ⊓ V) (U' ⊓ V)
  have hMeasureEq2 := ValuedLattice.val_sup_add_val_inf2 U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * hMeasureEq2 - m1

variable {y y' z z' : Filtration2 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem joint_measure_eq_prod : jointMeasure y z = y.extendedGroupLaw.prod z.extendedGroupLaw :=
  jointMeasure_unique y z (μ := y.extendedGroupLaw.prod z.extendedGroupLaw) fun a b => by
    rw [measureReal_prod_prod, distribution_Ici, distribution_Ici, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem prod_real_rect_union_le {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, RectangleRepresentation y y' (U j) (A j))
    (hV : ∀ j, RectangleRepresentation z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ leftSubmodule rightSubmodule : L}
    {A₀ leftEvent scale12 : Set (ℝ × ℝ)} (h₀ : RectangleRepresentation y y' U₀ A₀) (hp : RectangleRepresentation z z' leftSubmodule leftEvent) (hm : RectangleRepresentation z z' rightSubmodule scale12)
    (hMonic10 : U₀ ⊓ leftSubmodule ≤ W) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (leftEvent \ scale12)) ≤
      rel (W ⊓ leftSubmodule) rightSubmodule := by
  classical
  induction s using Finset.induction_on generalizing U₀ leftSubmodule rightSubmodule A₀ leftEvent scale12 with
  | empty =>
    have hU₀ := h₀.mem_hom_iff_intertwines h.bot h.top hy hy'
    have d : (jointMeasure z z').real (leftEvent \ scale12) = val leftSubmodule - val (leftSubmodule ⊓ rightSubmodule) := by
      rw [hp.val_eq_measure, (hp.inf2 hm).val_eq_measure]
      linarith [measureReal_inter_add_sdiff (μ := jointMeasure z z') (s := leftEvent) hm.measurable_set]
    have r := ValuedLattice.rel_mono_left (le_inf hMonic10 inf_le_right : U₀ ⊓ leftSubmodule ≤ W ⊓ leftSubmodule) rightSubmodule
    rw [ValuedLattice.rel, inf_assoc, h.mul _ hU₀ _ (hp.mem_hom_iff_intertwines h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.inf2 hm).mem_hom_iff_intertwines h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.val_eq_measure, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have hInductionSupU := ih (hW := hs) (h₀ := h₀.sup2 (hU k)) (hp := hp.inf2 (hV k)) (hm := hm)
      (hMonic10 := (h.sup_inf_le_of_independent (h₀.mem_hom_iff_intertwines h.bot h.top hy hy') ((hU k).mem_hom_iff_intertwines h.bot h.top hy hy')
        ((hp.inf2 (hV k)).mem_hom_iff_intertwines h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans hMonic10)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have hInductionSupV := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.sup2 (hV k)) (hMonic10 := hMonic10)
    rw [← inf_assoc] at hInductionSupU
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurable_set) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ hInductionSupU) (le_of_eq_of_le ?_ hInductionSupV)).trans (rel_inf_add_rel_sup_le _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem prod_real_iUnion_corner_le_val {J : Type*} [Countable J] (p q : J → RectangleThreshold) {W : L}
    (hW : ∀ j, gridCorner y y' (p j) ⊓ gridCorner z z' (q j) ≤ W) :
    ((jointMeasure y y').prod (jointMeasure z z')).real (⋃ j, normalize_to_quadric (p j) ×ˢ normalize_to_quadric (q j)) ≤ val W := by
  refine real_iUnion_le_of_finset fun s => ?_
  have := h.prod_real_rect_union_le hy hz hy' hz' s (A := fun j => normalize_to_quadric (p j)) (B := fun j => normalize_to_quadric (q j))
    (hU := fun j => RectangleRepresentation.single_rectangle (p j)) (hV := fun j => RectangleRepresentation.single_rectangle (q j))
        (hW := fun j _ => hW j)
    (h₀ := RectangleRepresentation.map_const_bot) (hp := RectangleRepresentation.top) (hm := RectangleRepresentation.map_const_bot) (hMonic10 := inf_le_left.trans bot_le)
  simpa [ValuedLattice.rel, CompleteValuedLattice.val_bot] using this

theorem prod_real_sum_inter_le (c c' : ℝ) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prod_real_iUnion_corner_le_val hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_below_of_lt_add hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_rat_pair_below_of_lt_add hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [normalize_to_quadric, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [gridCorner, extended_step_coe]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((inf_step_le_box_step_add y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((inf_step_le_box_step_add y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem prod_real_sum_union_le (c c' : ℝ) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prod_real_iUnion_corner_le_val hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_below_of_lt_add hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [normalize_to_quadric, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_pair_below_of_lt_add hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [normalize_to_quadric, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [gridCorner]
      exact le_sup_of_le_left ((inf_step_le_box_step_add y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [gridCorner]
      exact le_sup_of_le_right ((inf_step_le_box_step_add y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem distribution_sum_eq_convolution : jointMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointMeasure y y').prod (jointMeasure z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine measure_eq_of_marginals_and_corners ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, map_fst_jointMeasure, distribution_box, h.joint_measure_eq_prod hy hz,
        ← map_fst_jointMeasure y y',
      ← map_fst_jointMeasure z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, map_snd_jointMeasure, distribution_box, h.joint_measure_eq_prod hy' hz',
        ← map_snd_jointMeasure y y',
      ← map_snd_jointMeasure z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), jointMeasure_Ici_prod_Ici]
    exact h.prod_real_sum_inter_le hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), jointMeasure_union_Ici_eq_val_sup]
    exact h.prod_real_sum_union_le hy hz hy' hz' c c'

theorem dist_sum_sq_eq_add (hm : mass2 L = 1) (h0 : y.mean2 = y'.mean2) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : Filtration2 L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x x') :=
    ((memLp_fst_jointMeasure x x').sub (memLp_snd_jointMeasure x x')).integrable one_le_two
  have sq (x x' : Filtration2 L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointMeasure x x') :=
    ((memLp_fst_jointMeasure x x').sub (memLp_snd_jointMeasure x x')).integrable_sq
  have e (x : Filtration2 L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (jointMeasure y y').map g = x.extendedGroupLaw) :
      ∫ p, g p ∂jointMeasure y y' = x.mean2 := by
    rw [Filtration2.mean2, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂jointMeasure y y' = 0 := by
    rw [integral_sub ((memLp_fst_jointMeasure y y').integrable one_le_two) ((memLp_snd_jointMeasure y y').integrable one_le_two),
      e y _ measurable_fst (map_fst_jointMeasure y y'), e y' _ measurable_snd (map_snd_jointMeasure y y'), h0, sub_self]
  simp only [Filtration2.dist_sq_eq_integral_shiftOverlap]
  rw [h.distribution_sum_eq_convolution hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    jointMeasure_univ, jointMeasure_univ, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end IndependentPair

end AuxiliaryTheory
