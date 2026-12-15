/- Reading edition
Represents a Boolean algebra by sets of prime ideals, extends finite additive valuations
to measures and constructs a measure lattice under countable monotone closure.
-/

module

public import P.Auxiliary.M.MeasureSpaceLatticeRepresentations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasureLatticeRepresentation
variable {B : Type*} [BooleanAlgebra B]

def PrimeIdealSpace (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def exists_generated_comparable (b : B) : Set (PrimeIdealSpace B) := {I | b ∉ I.1}

theorem basicSet_top : exists_generated_comparable (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem basicSet_bot : exists_generated_comparable (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem basicSet_mono {a b : B} (h : a ≤ b) : exists_generated_comparable a ⊆ exists_generated_comparable b := fun I ha hb => ha (I.1.lower h hb)

theorem basicSet_sup (a b : B) : exists_generated_comparable (a ⊔ b) = exists_generated_comparable a ∪ exists_generated_comparable b := by
  ext I
  simp only [exists_generated_comparable, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem basicSet_inf (a b : B) : exists_generated_comparable (a ⊓ b) = exists_generated_comparable a ∩ exists_generated_comparable b :=
  (subset_inter (basicSet_mono inf_le_left) (basicSet_mono inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem basicSet_compl (a : B) : exists_generated_comparable aᶜ = (exists_generated_comparable a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (basicSet_inf _ _).symm.trans (by rw [inf_compl_eq_bot, basicSet_bot, bot_eq_empty])
  · exact (basicSet_sup _ _).symm.trans (by rw [sup_compl_eq_top, basicSet_top, top_eq_univ])

theorem basicSet_sdiff (a b : B) : exists_generated_comparable (a \ b) = exists_generated_comparable a \ exists_generated_comparable b := by
  rw [_root_.sdiff_eq, basicSet_inf, basicSet_compl, Set.sdiff_eq]

theorem exists_mem_all_basicSets {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ exists_generated_comparable (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem eq_bot_of_basicSet_empty {b : B} (h : exists_generated_comparable b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_mem_all_basicSets (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem le_of_basicSet_subset {a b : B} (h : exists_generated_comparable a ⊆ exists_generated_comparable b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_basicSet_empty (by rw [basicSet_sdiff, Set.sdiff_eq_empty.2 h]))

theorem basicSet_injective : Function.Injective (exists_generated_comparable : B → Set (PrimeIdealSpace B)) :=
  fun _ _ h => (le_of_basicSet_subset h.le).antisymm (le_of_basicSet_subset h.ge)

theorem isSetRing_range_basicSet : IsSetRing (range (exists_generated_comparable : B → Set (PrimeIdealSpace B))) where
  empty_mem := ⟨⊥, basicSet_bot⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basicSet_sup a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, basicSet_sdiff a b⟩

instance : MeasurableSpace (PrimeIdealSpace B) := .generateFrom (range exists_generated_comparable)

theorem measurableSet_basicSet (b : B) : MeasurableSet (exists_generated_comparable b) := .basic _ ⟨b, rfl⟩

theorem exists_measure_of_convex_asymptotics (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (PrimeIdealSpace B), ∀ b, ν (exists_generated_comparable b) = v b := by
  have inv : ∀ b : B, Function.invFun exists_generated_comparable (exists_generated_comparable b) = b := Function.leftInverse_invFun basicSet_injective
  let m : AddContent ℝ≥0∞ (range (exists_generated_comparable : B → Set (PrimeIdealSpace B))) :=
    isSetRing_range_basicSet.addContent_of_union (fun s => v (Function.invFun exists_generated_comparable s))
      (by rw [← basicSet_bot, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← basicSet_sup, inv, inv, inv]
        exact add a b (disjoint_iff.2 (eq_bot_of_basicSet_empty (by rw [basicSet_inf, h.inter_eq]))))
  have hm : ∀ b, m (exists_generated_comparable b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_range_basicSet fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_range_basicSet m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => exists_generated_comparable (b n) := funext fun n => (hb n).symm
      have hAnti : Antitone b := fun i j h => le_of_basicSet_subset (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_mem_all_basicSets hAnti ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((hAnti hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRing_range_basicSet.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRing_range_basicSet.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_finite_measure_of_val : ∃ ν : Measure (PrimeIdealSpace B), IsFiniteMeasure ν ∧ ∀ b, ν.real (exists_generated_comparable b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := exists_measure_of_convex_asymptotics (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CompleteValuedLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := ValuedLattice.val_sup_add_val_inf2 (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CompleteValuedLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CompleteValuedLattice.val_nonneg _) (CompleteValuedLattice.val_nonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← basicSet_top, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CompleteValuedLattice.val_nonneg _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (PrimeIdealSpace B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (exists_generated_comparable b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq_of_basicSet_ae_eq {a b : B} (h : exists_generated_comparable a =ᵐ[ν] exists_generated_comparable b) : a = b := by
  have le : ∀ {a b : B}, exists_generated_comparable a ≤ᵐ[ν] exists_generated_comparable b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteValuedLattice.eq_bot_of_val_nonpos ?_).trans ι.map_bot'.symm))
    rw [← hν, basicSet_sdiff, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem exists_basicSet_ae_eq (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (PrimeIdealSpace B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] exists_generated_comparable b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [basicSet_bot]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [basicSet_compl]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, exists_generated_comparable (b n) = ⋃ n, exists_generated_comparable (partialSups b n) := by
      refine (iUnion_mono fun n => basicSet_mono (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => exists_generated_comparable (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, basicSet_sup]
        exact union_subset ih (subset_iUnion (fun n => exists_generated_comparable (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => exists_generated_comparable (partialSups b n)) fun _ _ h => basicSet_mono (mono h))
    have lim' := CompleteValuedLattice.tendsto_val_iSup (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => basicSet_mono (le n)) ?_
      (MeasurableSet.iUnion fun n => measurableSet_basicSet _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem exists_measureLattice_of_boolean (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasureLattice (PrimeIdealSpace B) L, (∀ b, C.cell (exists_generated_comparable b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := exists_finite_measure_of_val ι
  have rep : ∀ E : Set (PrimeIdealSpace B), ∃ b, MeasurableSet E → E =ᵐ[ν] exists_generated_comparable b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (exists_basicSet_ae_eq inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (PrimeIdealSpace B)} {b : B}, MeasurableSet E → E =ᵐ[ν] exists_generated_comparable b → r E = b := fun hE h =>
    eq_of_basicSet_ae_eq inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurableSet_basicSet b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ basicSet_top.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (basicSet_inf (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (basicSet_sup (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end AuxiliaryTheory.MeasureLatticeRepresentation
