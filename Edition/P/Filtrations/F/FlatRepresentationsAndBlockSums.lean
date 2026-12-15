/- Reading edition
Develops flat representations of square integrable functions by filtrations, proving
uniqueness and complementarity of consistent block sums for measurable sets and that
negated functions give opposite filtrations.
-/

module

public import P.Filtrations.F.FlatRepresentationGramIdentities
public import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2
open MetricCone
namespace Flat
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : Filtration2 L} {A B : Set Ω} {S T : L}

theorem consistentBlockSum.unique2 (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum A T) : S = T := by
  have h := congrArg (fun w : Filtration2 L => w.step 1) (Flat.unique2 hS.rep hT.rep)
  simpa only [step_indicator_of_pos_le_one _ one_pos le_rfl] using h

theorem consistentBlockSum.congr (hS : Φ.consistentBlockSum A S) (h : A = B) : Φ.consistentBlockSum B S := h ▸ hS

theorem of_equiv2 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : IsOpposite x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.unique2 h (Flat.topPath Φ)

theorem eval_pairing_cancels (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : CancelsOnSteps x y z := by
  rw [(of_equiv2 hx hy).compatible_iff_inner_add_eq_zero, Φ.inner_eq_integral_mul hz hx, Φ.inner_eq_integral_mul hz hy]
  simp [integral_neg]

theorem rep_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : IsOpposite x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.measurable_coe_real hx).neg (Φ.memLp hx).neg
  rw [(of_equiv2 hx hy').eq_of_compatible_opposite h (eval_pairing_cancels hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem consistentBlockSum_empty (Φ : Flat L ν) : Φ.consistentBlockSum ∅ ⊥ := by
  obtain ⟨S, hS⟩ := exists_consistentBlockSum Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra hNonzero
    have hWitness := ValuedLattice.strict (bot_lt_iff_ne_bot.2 hNonzero)
    rw [hS.val_eq_measure, CompleteValuedLattice.val_bot] at hWitness
    simp at hWitness
  exact e ▸ hS

theorem consistentBlockSum_univ (Φ : Flat L ν) : Φ.consistentBlockSum univ ⊤ := by
  obtain ⟨S, hS⟩ := exists_consistentBlockSum Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra hNonzero
    have hWitness := ValuedLattice.strict (lt_top_iff_ne_top.2 hNonzero)
    rw [hS.val_eq_measure, real_univ_eq_rank Φ] at hWitness
    exact lt_irrefl (mass2 L) hWitness
  exact e ▸ hS

theorem consistentBlockSum.finset_sup2 {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.consistentBlockSum (E j) (U j)) : Φ.consistentBlockSum (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using consistentBlockSum_empty Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).sup2 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem consistentBlockSum.isCompl_step_of_no_atom (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.inf2 hT).congr (inter_compl_self A)).unique2 (consistentBlockSum_empty Φ))
    (((hS.sup2 hT).congr (union_compl_self A)).unique2 (consistentBlockSum_univ Φ))

theorem consistentBlockSum.split {U : L} (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum Aᶜ T) (hU : Φ.consistentBlockSum B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.inf2 hS).sup2 (hU.inf2 hT)).congr (inter_union_compl B A)).unique2 hU).symm

theorem rep_of_superlevel_steps (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.consistentBlockSum (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← Filtration2.ext (funext fun a => (consistentBlockSum_superlevel hy a).unique2 (h a))]
  exact hy

theorem translate2 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.translate2 c) := by
  refine rep_of_superlevel_steps ((Φ.measurable_coe_real hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [step_translate]
  refine (consistentBlockSum_superlevel hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem CompatibleOppositePairs.exists_flat_rep_neg {L : Type*} [CompleteValuedLattice L] {J : Type} [Fintype J] {x x' : J → Filtration2 L}
    (h : CompatibleOppositePairs x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : CompatibleOppositePairs (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.of_equiv2 j, (h.of_equiv2 j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.eval_pairing_cancels i k
    · exact (h.eval_pairing_cancels i k).symm
    · exact ⟨(h.eval_pairing_cancels i k).1.symm, (h.eval_pairing_cancels i k).2.symm⟩
    · exact ⟨(h.eval_pairing_cancels i k).2.symm, (h.eval_pairing_cancels i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.exists_flat_coordinate_representation
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.rep_neg (hΦ (.inl j)) (hΦ (.inr j)) (h.of_equiv2 j)⟩⟩

end AuxiliaryTheory.Filtration2
