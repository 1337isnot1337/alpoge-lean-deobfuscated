/- Reading edition
Introduces independent sublattice pairs with multiplicative valuation, proves
measure-limit and marginal-uniqueness lemmas, and bounds product joint measures of sum
regions by valuations of summed filtration steps.
-/

module

public import P.Auxiliary.U.UpperRectangleLatticeRepresentation
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone ValuedLattice Filtration2

theorem real_le_iInter_of_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurable_coe_real : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurable_coe_real n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem real_iUnion_le_of_finset {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem measure_eq_of_marginals_and_corners {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine measure_ext_Ici_prod_Ici fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (real_le_iInter_of_le (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (real_le_iInter_of_le (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have val_sup_add_val_inf2 : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := val_sup_add_val_inf2 μ
  have h₂ := val_sup_add_val_inf2 ν
  rw [fst, snd] at h₁
  linarith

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
  refine (eq_of_le_of_val_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := val_sup_add_val_inf2 (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (val_sup_add_val_inf2 U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : Filtration2 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem joint_measure_eq_prod : jointMeasure y z = y.extendedGroupLaw.prod z.extendedGroupLaw :=
  jointMeasure_unique y z fun a b => by rw [measureReal_prod_prod, distribution_Ici, distribution_Ici, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem prod_real_rect_union_le {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, RectangleRepresentation y y' (U j) (A j))
    (hV : ∀ j, RectangleRepresentation z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ leftSubspace rightSubspace : L}
    {A₀ polyRight CompatibleReduction : Set (ℝ × ℝ)} (h₀ : RectangleRepresentation y y' U₀ A₀) (hp : RectangleRepresentation z z' leftSubspace polyRight) (hm : RectangleRepresentation z z' rightSubspace CompatibleReduction)
    (hMonic10 : U₀ ⊓ leftSubspace ≤ W) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (polyRight \ CompatibleReduction)) ≤
      rel (W ⊓ leftSubspace) rightSubspace := by
  classical
  have hUMem : ∀ {U A}, RectangleRepresentation y y' U A → U ∈ 𝒜 := fun k => k.mem_hom_iff_intertwines h.bot h.top hy hy'
  have hVMem : ∀ {V B}, RectangleRepresentation z z' V B → V ∈ ℬ := fun k => k.mem_hom_iff_intertwines h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ leftSubspace rightSubspace A₀ polyRight CompatibleReduction with
  | empty =>
    refine le_trans (le_of_eq ?_) (rel_mono_left (le_inf hMonic10 inf_le_right) rightSubspace)
    have split := measureReal_inter_add_sdiff (μ := jointMeasure z z') (s := polyRight) hm.measurable_set (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (hUMem h₀) _ (hVMem hp), h.mul _ (hUMem h₀) _ (hVMem (hp.inf2 hm)), h₀.val_eq_measure,
      hp.val_eq_measure, (hp.inf2 hm).val_eq_measure, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.sup2 (hU j)) (hp.inf2 (hV j)) hm
      ((h.sup_inf_le_of_independent (hUMem h₀) (hUMem (hU j)) (hVMem (hp.inf2 (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans hMonic10)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have hIH := ih hW' h₀ hp (hm.sup2 (hV j)) hMonic10
    have hValInf := val_inf_add_le_val_inf_sup (W ⊓ leftSubspace) rightSubspace (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside hIH).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (leftSubspace ⊓ V j) ⊓ rightSubspace = W ⊓ leftSubspace ⊓ (rightSubspace ⊓ V j) by ac_rfl, ← inf_assoc W leftSubspace (V j)]
      linarith

theorem prod_real_iUnion_corner_le_val {J : Type*} [Countable J] (p q : J → RectangleThreshold) {W : L}
    (hW : ∀ j, gridCorner y y' (p j) ⊓ gridCorner z z' (q j) ≤ W) :
    ((jointMeasure y y').prod (jointMeasure z z')).real (⋃ j, normalize_to_quadric (p j) ×ˢ normalize_to_quadric (q j)) ≤ val W :=
  real_iUnion_le_of_finset fun s => by
    have := h.prod_real_rect_union_le hy hz hy' hz' s (fun j => .single_rectangle (p j)) (fun j => .single_rectangle (q j)) (fun j _ => hW j)
      .map_const_bot .top .map_const_bot (inf_le_left.trans bot_le)
    simpa [rel, CompleteValuedLattice.val_bot] using this

theorem prod_real_sum_inter_le (c c' : ℝ) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prod_real_iUnion_corner_le_val hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [normalize_to_quadric, upper_ray_coe, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [gridCorner, extended_step_coe]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using inf_step_le_box_step_add y z a.1 (c - a.1))
      (by simpa using inf_step_le_box_step_add y' z' a.2 (c' - a.2))

theorem prod_real_sum_union_le (c c' : ℝ) :
    ((jointMeasure y y').prod (jointMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.prod_real_iUnion_corner_le_val hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, normalize_to_quadric, upper_ray_coe, upper_ray_bot, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, normalize_to_quadric, upper_ray_coe, upper_ray_bot, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [gridCorner] using inf_step_le_box_step_add y z a (c - a))
    · exact le_sup_of_le_right (by simpa [gridCorner] using inf_step_le_box_step_add y' z' a (c' - a))

theorem distribution_sum_eq_convolution : jointMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointMeasure y y').prod (jointMeasure z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine measure_eq_of_marginals_and_corners ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [map_fst_jointMeasure, distribution_box, h.joint_measure_eq_prod hy hz, ← map_fst_jointMeasure y y', ← map_fst_jointMeasure z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [map_snd_jointMeasure, distribution_box, h.joint_measure_eq_prod hy' hz', ← map_snd_jointMeasure y y', ← map_snd_jointMeasure z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), jointMeasure_Ici_prod_Ici]
    exact h.prod_real_sum_inter_le hy hz hy' hz' c c'
  · have shape := ((RectangleRepresentation.single_rectangle (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).sup2 (.single_rectangle (⊥, c'))).val_eq_measure
    simp only [gridCorner, normalize_to_quadric, extended_step_coe, extended_step_bot, inf_top_eq, top_inf_eq, upper_ray_coe, upper_ray_bot] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.prod_real_sum_union_le hy hz hy' hz' c c'

theorem dist_sum_sq_eq_add (hm : mass2 L = 1) (h0 : y.mean2 = y'.mean2) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have hProb : ∀ x x' : Filtration2 L, IsProbabilityMeasure (jointMeasure x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [jointMeasure_univ, hm])
  have mem : ∀ x x' : Filtration2 L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointMeasure x x') := fun x x' =>
    (memLp_fst_jointMeasure x x').sub (memLp_snd_jointMeasure x x')
  have zero : ∫ p, (p.1 - p.2) ∂jointMeasure y y' = 0 := by
    rw [integral_sub (integrable_fst y y') (integrable_snd y y'), ← degree_eq_integral_fst, ← degree_eq_integral_snd, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (jointMeasure z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (jointMeasure y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, dist_sq_eq_integral_shiftOverlap, h.distribution_sum_eq_convolution hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(jointMeasure y y').prod (jointMeasure z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end IndependentPair

end AuxiliaryTheory
