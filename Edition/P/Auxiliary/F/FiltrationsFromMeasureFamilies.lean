/- Reading edition
Represents an almost everywhere antitone family of sets with prescribed masses as
superlevel sets of a measurable function, and builds a measure on a product with given
marginal realizing a decreasing family of measures.
-/

module

public import P.Auxiliary.F.FiltrationsFromDistributionTails

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasureFiltrations

section Level
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {A : ℝ → Set X}
  {ρ : Measure ℝ} [IsFiniteMeasure ρ]

open Classical in
private def top (A : ℝ → Set X) (p : X) : EReal :=
  ⨆ q : ℚ, if p ∈ A q then ((q : ℝ) : EReal) else ⊥

private theorem measurable_top (hA : ∀ a, MeasurableSet (A a)) : Measurable (top A) :=
  Measurable.iSup fun q => Measurable.ite (hA q) measurable_const measurable_const

omit [MeasurableSpace X] in
private theorem le_top_of_mem {p : X} {q : ℚ} (h : p ∈ A q) : ((q : ℝ) : EReal) ≤ top A p :=
  le_iSup_of_le q (by simp [h])

omit [MeasurableSpace X] in
private theorem exists_rat_mem_of_lt_top {p : X} {a : ℝ} (h : (a : EReal) < top A p) :
    ∃ q : ℚ, a < q ∧ p ∈ A q := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 h
  by_cases hp : p ∈ A q <;> simp [hp] at hq
  exact ⟨q, hq, hp⟩

private theorem top_ne_bot_ae (hA : ∀ a, MeasurableSet (A a))
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∀ᵐ p ∂P, top A p ≠ ⊥ := by
  have hU : P.real (⋃ n : ℕ, A (-(n : ℝ)))ᶜ = 0 := by
    have ht := (tendsto_measureReal_Ici_neg_nat (ρ := ρ)).const_sub (P.real univ)
    rw [← hu, sub_self] at ht
    refine le_antisymm (ge_of_tendsto' ht fun n => ?_) measureReal_nonneg
    rw [← hρ, ← measureReal_compl (hA _)]
    exact measureReal_mono (compl_subset_compl.2 (subset_iUnion (fun n : ℕ => A (-(n : ℝ))) n))
  filter_upwards [ae_iff.2 ((measureReal_eq_zero_iff).1 hU)] with p hp
  obtain ⟨n, hn⟩ := mem_iUnion.1 hp
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_top_of_mem (q := -n) (by simpa using hn))

omit [IsFiniteMeasure P] in
private theorem mem_of_lt_top_ae (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a) (a : ℝ) :
    ∀ᵐ p ∂P, (a : EReal) < top A p → p ∈ A a := by
  have : ∀ᵐ p ∂P, ∀ q : {q : ℚ // a < q}, p ∈ A q → p ∈ A a :=
    ae_all_iff.2 fun q => anti a q q.2.le
  filter_upwards [this] with p hp h
  obtain ⟨q, hq, hm⟩ := exists_rat_mem_of_lt_top h
  exact hp ⟨q, hq⟩ hm

private theorem top_ne_top_ae (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) : ∀ᵐ p ∂P, top A p ≠ ⊤ := by
  have h1 : ∀ᵐ p ∂P, ∀ n : ℕ, ((n : ℝ) : EReal) < top A p → p ∈ A n :=
    ae_all_iff.2 fun n => mem_of_lt_top_ae anti n
  have h0 : P.real (⋂ n : ℕ, A n) = 0 := by
    refine le_antisymm (ge_of_tendsto' (tendsto_measureReal_Ici_nat_zero (ρ := ρ)) fun n => ?_)
      measureReal_nonneg
    rw [← hρ]
    exact measureReal_mono (iInter_subset _ n)
  have h2 := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0)
  filter_upwards [h1, h2] with p hp hn ht
  exact hn (mem_iInter.2 fun n => hp n (by rw [ht]; exact EReal.coe_lt_top _))

theorem exists_model_at_tower_stage (hA : ∀ a, MeasurableSet (A a)) (anti : ∀ a b, a ≤ b → A b ≤ᵐ[P] A a)
    (hρ : ∀ a, P.real (A a) = ρ.real (Ici a)) (hu : P.real univ = ρ.real univ) :
    ∃ T : X → ℝ, Measurable T ∧ ∀ a, {p | a ≤ T p} =ᵐ[P] A a := by
  refine ⟨fun p => (top A p).toReal, (measurable_top hA).ereal_toReal, fun a => ?_⟩
  have hfin : ∀ᵐ p ∂P, top A p = ((top A p).toReal : EReal) := by
    filter_upwards [top_ne_bot_ae hA hρ hu, top_ne_top_ae anti hρ] with p h1 h2
    exact (EReal.coe_toReal h2 h1).symm
  have hAeLe : A a ≤ᵐ[P] {p | a ≤ (top A p).toReal} := by
    have : ∀ᵐ p ∂P, ∀ q : {q : ℚ // (q : ℝ) < a}, p ∈ A a → p ∈ A q :=
      ae_all_iff.2 fun q => anti q a q.2.le
    filter_upwards [this, hfin] with p hp hf hpa
    rw [← EReal.coe_le_coe_iff, ← hf]
    by_contra hlt
    obtain ⟨q, hLtQ, hQLt⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hlt)
    exact hLtQ.not_ge (le_top_of_mem (hp ⟨q, EReal.coe_lt_coe_iff.1 hQLt⟩ hpa))
  have hle : P.real {p | a ≤ (top A p).toReal} ≤ P.real (A a) := by
    rw [hρ a]
    refine ge_of_tendsto' (tendsto_measureReal_Ici_from_left (ρ := ρ) a) fun n => ?_
    rw [← hρ]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [mem_of_lt_top_ae anti (a - 1 / (n + 1)), hfin] with p hp hf hpa
    exact hp (by rw [hf]; exact_mod_cast (sub_lt_self a Nat.one_div_pos_of_nat).trans_le hpa)
  exact (ae_eq_of_ae_subset_of_measure_ge hAeLe
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle)
    (hA a).nullMeasurableSet (measure_ne_top _ _)).symm
end Level

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

private def subgraph (m ν : Measure Ω) : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv ν p.1}

omit [IsFiniteMeasure ν] in
private theorem measurableSet_subgraph (m : Measure Ω) : MeasurableSet (subgraph m ν) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    ((m.measurable_rnDeriv ν).comp measurable_fst)

private theorem volume_of_real_lt_inter_unit_interval {r : ℝ≥0∞} (hr : r ≤ 1) :
    volume ({u | ENNReal.ofReal u < r} ∩ Ioo (0 : ℝ) 1) = r := by
  have hr' : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
  have h1 : r.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr
  have hs : {u : ℝ | ENNReal.ofReal u < r} ∩ Ioo 0 1 = Ioo 0 r.toReal := by
    ext u
    have := @ENNReal.ofReal_lt_iff_lt_toReal u r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    grind
  rw [hs, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hr']

private theorem prod_inter_rnDerivSubgraph_eq {m : Measure Ω} (h : m ≤ ν) {E : Set Ω} (hE : MeasurableSet E) :
    ν.prod (volume.restrict (Ioo (0 : ℝ) 1)) (Prod.fst ⁻¹' E ∩ subgraph m ν) = m E := by
  have := isFiniteMeasure_of_le ν h
  rw [Measure.prod_apply ((measurable_fst hE).inter (measurableSet_subgraph m)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) E,
    ← lintegral_indicator hE]
  refine lintegral_congr_ae ((Measure.rnDeriv_le_one_of_le h).mono fun ω hω => ?_)
  by_cases hOmegaMem4 : ω ∈ E <;> simp [subgraph, hOmegaMem4, preimage, volume_of_real_lt_inter_unit_interval hω]

theorem exists_joint_measure_of_tails {m : ℝ → Measure Ω} (hle : ∀ a, m a ≤ ν) (anti : Antitone m)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ a, (m a).real univ = ρ.real (Ici a))
    (hu : ν.real univ = ρ.real univ) :
    ∃ μ : Measure (Ω × ℝ), μ.map Prod.fst = ν ∧
      ∀ E a, MeasurableSet E → μ (E ×ˢ Ici a) = m a E := by
  have hmono : ∀ a b, a ≤ b → (m b).rnDeriv ν ≤ᵐ[ν] (m a).rnDeriv ν := fun a b hab => by
    have := isFiniteMeasure_of_le ν (hle a)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((m b).measurable_rnDeriv ν)
      fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (hle a))]
    exact (Measure.setLIntegral_rnDeriv_le s).trans (Measure.le_iff'.1 (anti hab) s)
  obtain ⟨T, hT, hTProp⟩ := exists_model_at_tower_stage (P := ν.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    (A := fun a => subgraph (m a) ν) (ρ := ρ) (fun a => measurableSet_subgraph _)
    (fun a b hab => (Measure.quasiMeasurePreserving_fst.ae (hmono a b hab)).mono
      fun p hp (hq : ENNReal.ofReal p.2 < (m b).rnDeriv ν p.1) => (lt_of_lt_of_le hq hp : _))
    (fun a => by
      rw [← hρ]
      simpa [measureReal_def] using congrArg ENNReal.toReal (prod_inter_rnDerivSubgraph_eq (hle a) .univ))
    (by simp [← hu, measureReal_def, ← univ_prod_univ, Measure.prod_prod, Real.volume_Ioo])
  have hg : Measurable fun p : Ω × ℝ => (p.1, T p) := measurable_fst.prodMk hT
  refine ⟨(ν.prod (volume.restrict (Ioo (0 : ℝ) 1))).map fun p => (p.1, T p), ?_,
    fun E a hE => ?_⟩
  · rw [Measure.map_map measurable_fst hg]
    simp [Function.comp_def, Real.volume_Ioo]
  · rw [Measure.map_apply hg (hE.prod measurableSet_Ici)]
    exact (measure_congr (ae_eq_set_inter (ae_eq_refl _) (hTProp a))).trans (prod_inter_rnDerivSubgraph_eq (hle a) hE)

omit [IsFiniteMeasure ν] in
theorem measure_add_tail_le_of_rectangles {μ : Measure (Ω × ℝ)} {g : Ω → ℝ} (hg : Measurable g) {b δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ s E, MeasurableSet E → (∀ ω ∈ E, s ≤ g ω) → μ (E ×ˢ Ici (b - s)) ≤ ν E)
    {E : Set Ω} (hE : MeasurableSet E) : μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ≤ ν E := by
  set F : ℤ → Set Ω := fun k => E ∩ (g · / δ) ⁻¹' Ico (k : ℝ) (k + 1)
  have hMeasurable : ∀ k, MeasurableSet (F k) := fun k => hE.inter (hg.div_const δ measurableSet_Ico)
  have hd : Pairwise (Function.onFun Disjoint F) := fun k l hNe =>
    ((pairwise_disjoint_Ico_intCast ℝ hNe).preimage _).mono inter_subset_right inter_subset_right
  have hcov : {p : Ω × ℝ | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1} ⊆
      ⋃ k : ℤ, F k ×ˢ Ici (b - k * δ) := by
    rintro ⟨ω, t⟩ ⟨hω, hb⟩
    have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (g ω / δ))
    exact mem_iUnion.2
      ⟨⌊g ω / δ⌋, ⟨hω, Int.floor_le _, Int.lt_floor_add_one _⟩, mem_Ici.2 (by linarith)⟩
  calc μ {p | p.1 ∈ E ∧ b + δ ≤ p.2 + g p.1}
      ≤ μ (⋃ k : ℤ, F k ×ˢ Ici (b - k * δ)) := measure_mono hcov
    _ ≤ ∑' k : ℤ, μ (F k ×ˢ Ici (b - k * δ)) := measure_iUnion_le _
    _ ≤ ∑' k : ℤ, ν (F k) :=
      ENNReal.tsum_le_tsum fun k => h _ _ (hMeasurable k) fun ω hω => (le_div_iff₀ hδ).1 hω.2.1
    _ = ν (⋃ k : ℤ, F k) := (measure_iUnion hd hMeasurable).symm
    _ ≤ ν E := measure_mono (iUnion_subset fun _ => inter_subset_left)

end AuxiliaryTheory.MeasureFiltrations
