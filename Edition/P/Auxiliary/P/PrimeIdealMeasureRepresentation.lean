/- Reading edition
Builds the prime-ideal space of a Boolean algebra with basic sets, embeds the algebra into
a set ring, and extends finitely additive valuations to measures realizing lattice
elements as cells.
-/

module

public import P.Auxiliary.M.MeasureLatticeLevelSetFiltrations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.Realization3
variable {B : Type*} [BooleanAlgebra B]

def PrimeIdealSpace (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def exists_generated_comparable (b : B) : Set (PrimeIdealSpace B) := {I | b ∉ I.1}

private theorem mem_basic_open_iff {b : B} {I : PrimeIdealSpace B} : I ∈ exists_generated_comparable b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] mem_basic_open_iff

theorem basicSet_top : exists_generated_comparable (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem basicSet_bot : exists_generated_comparable (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem basicSet_mono {a b : B} (h : a ≤ b) : exists_generated_comparable a ⊆ exists_generated_comparable b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem basicSet_sup (a b : B) : exists_generated_comparable (a ⊔ b) = exists_generated_comparable a ∪ exists_generated_comparable b := by
  ext; simp [imp_iff_not_or]

theorem basicSet_inf (a b : B) : exists_generated_comparable (a ⊓ b) = exists_generated_comparable a ∩ exists_generated_comparable b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem basicSet_compl (a : B) : exists_generated_comparable aᶜ = (exists_generated_comparable a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem basicSet_sdiff (a b : B) : exists_generated_comparable (a \ b) = exists_generated_comparable a \ exists_generated_comparable b := by
  rw [_root_.sdiff_eq (x := a), basicSet_inf, basicSet_compl, Set.sdiff_eq]

theorem exists_mem_all_basicSets {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ exists_generated_comparable (b n) := by
  have hComplIdeal : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (hComplIdeal.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, hJPrime, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, hJPrime⟩, fun n => hJPrime.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal hComplIdeal).2 ⟨n, le_rfl⟩))⟩

theorem eq_bot_of_basicSet_empty {b : B} (h : exists_generated_comparable b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := exists_mem_all_basicSets (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem le_of_basicSet_subset {a b : B} (h : exists_generated_comparable a ⊆ exists_generated_comparable b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_basicSet_empty (by rw [basicSet_sdiff, sdiff_eq_empty.2 h]))

theorem basicSet_injective : Function.Injective (exists_generated_comparable : B → Set (PrimeIdealSpace B)) :=
  fun _ _ h => le_antisymm (le_of_basicSet_subset h.subset) (le_of_basicSet_subset h.symm.subset)

theorem isSetRing_range_basicSet : IsSetRing (range (exists_generated_comparable : B → Set (PrimeIdealSpace B))) where
  empty_mem := ⟨⊥, basicSet_bot⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, basicSet_sup a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, basicSet_sdiff a b⟩

instance : MeasurableSpace (PrimeIdealSpace B) := .generateFrom (range exists_generated_comparable)

theorem measurableSet_basicSet (b : B) : MeasurableSet (exists_generated_comparable b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem exists_measure_extend (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (PrimeIdealSpace B), ∀ b, ν (exists_generated_comparable b) = v b := by
  have hC := isSetRing_range_basicSet (B := B)
  let m := Function.extend exists_generated_comparable v 0
  have hm : ∀ b, m (exists_generated_comparable b) = v b := basicSet_injective.extend_apply v 0
  have hAddRelation : ∀ {s t : Set (PrimeIdealSpace B)}, s ∈ range exists_generated_comparable → t ∈ range exists_generated_comparable → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← basicSet_sup, hm, hm, hm,
      add a b (disjoint_iff.2 (eq_bot_of_basicSet_empty ((basicSet_inf a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← basicSet_bot (B := B), hm, bot]) hAddRelation
  have hμ : ∀ b, μ (exists_generated_comparable b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => le_of_basicSet_subset (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! hNonzero
        obtain ⟨I, hI⟩ := exists_mem_all_basicSets hanti hNonzero
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [CompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_finite_measure_of_val :
    ∃ ν : Measure (PrimeIdealSpace B), IsFiniteMeasure ν ∧ ∀ b, ν.real (exists_generated_comparable b) = val (ι b) := by
  have hValIotaNonneg : ∀ b, 0 ≤ val (ι b) := fun b => CompleteValuedLattice.val_nonneg _
  have hAddRelation : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (hValIotaNonneg a) (hValIotaNonneg b), ← ValuedLattice.val_sup_add_val_inf2 (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, CompleteValuedLattice.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := exists_measure_extend (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [CompleteValuedLattice.val_bot]) hAddRelation (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨basicSet_top (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (hValIotaNonneg b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (PrimeIdealSpace B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (exists_generated_comparable b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_basicSet_ae_eq {a b : B} (h : exists_generated_comparable a =ᵐ[ν] exists_generated_comparable b) : a = b := by
  have key : ∀ {a b : B}, ν (exists_generated_comparable a \ exists_generated_comparable b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, basicSet_sdiff, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem exists_basicSet_ae_eq (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (PrimeIdealSpace B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] exists_generated_comparable b := by
  refine MeasurableSpace.generateFrom_induction (range exists_generated_comparable)
    (fun E _ => ∃ b, E =ᵐ[ν] exists_generated_comparable b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq basicSet_bot.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, basicSet_compl b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, exists_generated_comparable (partialSups b n) ⊆ ⋃ i, exists_generated_comparable (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (exists_generated_comparable (partialSups b n))) atTop
      (𝓝 (ν.real (exists_generated_comparable c))) := by
    simpa only [hν, hc] using CompleteValuedLattice.tendsto_val_iSup (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => basicSet_mono ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => measurableSet_basicSet _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem exists_measureLattice_of_boolean (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasureLattice (PrimeIdealSpace B) L, (∀ b, C.cell (exists_generated_comparable b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := exists_finite_measure_of_val ι
  let g : Set (PrimeIdealSpace B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] exists_generated_comparable b
  have hg : ∀ {E b}, E =ᵐ[ν] exists_generated_comparable b → g E = b := fun {E b} h =>
    eq_of_basicSet_ae_eq inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] exists_generated_comparable b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] exists_generated_comparable (g E) := fun hE =>
    Classical.epsilon_spec (exists_basicSet_ae_eq inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := exists_generated_comparable b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq basicSet_top.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (basicSet_inf _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (basicSet_sup _ _).symm)), SupHomClass.map_sup]
end Cells

end AuxiliaryTheory.Realization3
