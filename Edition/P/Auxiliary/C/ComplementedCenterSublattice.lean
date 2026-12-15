/- Reading edition
Defines complementary pairs splitting every element of a sublattice, proves closure under
meets, joins and monotone limits, forms the center sublattice, and represents it by
measurable cells.
-/

module

public import P.Auxiliary.P.PrimeIdealMeasureRepresentation

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace AuxiliaryTheory.Realization3
variable {L : Type*} [CompleteValuedLattice L] {K : Sublattice L}

structure HasUniversalOppositesForFixedPoints (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

private theorem val_sup_eq_add_of_disjoint {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := ValuedLattice.val_sup_add_val_inf2 a b
  rwa [h.eq_bot, CompleteValuedLattice.val_bot, add_zero] at this

private theorem mem_of_tendsto_val_of_closed (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, ValuedLattice.dist2 b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem split_iff_val_add {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← val_sup_eq_add_of_disjoint (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (ValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace HasUniversalOppositesForFixedPoints
variable {e e' f f' : L}

theorem symm (h : HasUniversalOppositesForFixedPoints K e e') : HasUniversalOppositesForFixedPoints K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : HasUniversalOppositesForFixedPoints K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_compl_of_disjoint (h : HasUniversalOppositesForFixedPoints K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem compl_unique (h : HasUniversalOppositesForFixedPoints K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine ValuedLattice.eq_of_le_of_val_le (h.le_compl_of_disjoint hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [val_sup_eq_add_of_disjoint c.disjoint, val_sup_eq_add_of_disjoint h.isCompl.disjoint] at this
  linarith

theorem lower_left_trace_eq_zero (h : HasUniversalOppositesForFixedPoints K e e') (g : HasUniversalOppositesForFixedPoints K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_compl_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem sup_inf_distrib (h : HasUniversalOppositesForFixedPoints K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem inf2 (h : HasUniversalOppositesForFixedPoints K e e') (g : HasUniversalOppositesForFixedPoints K f f') : HasUniversalOppositesForFixedPoints K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.sup_inf_distrib h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem sup2 (h : HasUniversalOppositesForFixedPoints K e e') (g : HasUniversalOppositesForFixedPoints K f f') : HasUniversalOppositesForFixedPoints K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.inf2 g.symm).symm

theorem iSup_of_monotone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, HasUniversalOppositesForFixedPoints K (e n) (e' n))
    (mono : Monotone e) : HasUniversalOppositesForFixedPoints K (⨆ n, e n) (⨅ n, e' n) := by
  have hComplementAntitone : Antitone e' := fun m n hmn => (h m).lower_left_trace_eq_zero (h n) (mono hmn)
  have hSupInfDisjoint : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, CompleteValuedLattice.inf_iSup_directed mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨mem_of_tendsto_val_of_closed closed (fun n => (h n).mem) (fun n => ?_) (CompleteValuedLattice.tendsto_val_iSup mono),
    mem_of_tendsto_val_of_closed closed (fun n => (h n).mem') (fun n => ?_) (CompleteValuedLattice.tendsto_val_iInf hComplementAntitone),
    ⟨hSupInfDisjoint, ?_⟩, fun S hS => (split_iff_val_add hSupInfDisjoint).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (split_iff_val_add (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [ValuedLattice.valDist_of_le (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, CompleteValuedLattice.sup_iInf_directed hComplementAntitone.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [CompleteValuedLattice.inf_iSup_directed mono.directed_le, inf_iInf]
    exact (CompleteValuedLattice.tendsto_val_iSup fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (CompleteValuedLattice.tendsto_val_iInf fun m n hmn => inf_le_inf_left S (hComplementAntitone hmn))
end HasUniversalOppositesForFixedPoints

def complementedSublattice (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', HasUniversalOppositesForFixedPoints K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.sup2 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.inf2 hb⟩

theorem iInf_mem_center_of_antitone (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ complementedSublattice K)
    (anti : Antitone e) : ⨅ n, e n ∈ complementedSublattice K := by
  choose c hc using h
  exact ⟨_, (HasUniversalOppositesForFixedPoints.iSup_of_monotone closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).lower_left_trace_eq_zero (hc m) (anti hmn)).symm⟩

theorem exists_cells_of_closed.{u} {L : Type u} [CompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasureLattice Ω L),
      (∀ e ∈ complementedSublattice K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.IsCellSplit S := by
  let _ : BoundedOrder (complementedSublattice K) :=
    Subtype.boundedOrder ⟨⊤, (HasUniversalOppositesForFixedPoints.top hb ht).symm⟩ ⟨⊥, HasUniversalOppositesForFixedPoints.top hb ht⟩
  let _ : DistribLattice (complementedSublattice K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.sup_inf_distrib b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (complementedSublattice K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (complementedSublattice K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (complementedSublattice K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, hCProperty, hCMaximal⟩ := exists_measureLattice_of_boolean (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, HasUniversalOppositesForFixedPoints.iSup_of_monotone closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨PrimeIdealSpace (complementedSublattice K), inferInstance, C,
    fun e he => ⟨exists_generated_comparable (⟨e, he⟩ : complementedSublattice K), measurableSet_basicSet _, hCProperty _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := hCMaximal E
  obtain ⟨hComplementBound, hb2⟩ := hCMaximal Eᶜ
  obtain ⟨b', hBPrimeSpec⟩ := b.2
  have hc := C.cell_isCompl hE
  rw [hb1] at hc ⊢
  rw [hBPrimeSpec.compl_unique (hb2 ▸ hComplementBound.2.choose_spec.mem) hc]
  exact hBPrimeSpec.cut S hS

end AuxiliaryTheory.Realization3
