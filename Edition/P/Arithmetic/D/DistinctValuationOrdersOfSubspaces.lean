/- Reading edition
Shows that a sum with a higher-order term is nonzero and that elements with distinct
valuation orders at a place are linearly independent. A finite-dimensional subspace
realizes exactly finrank many distinct orders.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace DistinctOrders

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem add_ne_zero_of_upperTail (hC : FunctionFieldInputs) (P : Place5 L K) {a b : K} (ha : a ≠ 0) (hb : P.OrderAtLeast3 (P.order3 a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with hcNe9 | hb1
  · rw [hcNe9] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.order_neg10 hC.existence3] at hb1
    omega

theorem linearIndependent_of_distinct_orders (hC : FunctionFieldInputs) (P : Place5 L K) {ι : Type} (v : ι → K) (hWitness : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.order3 (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have hNonempty : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, hi0Mem, hi0Min⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.order3 (v j)) hNonempty
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 hi0Mem
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (hWitness i0)
  have hValSmul : P.order3 (g i0 • v i0) = P.order3 (v i0) := by
    rw [Algebra.smul_def]
    exact P.order_const_mul hC.existence3 hC.valZero hmem.2 _
  have hTailRest : P.OrderAtLeast3 (P.order3 (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.bounded_sum27 hC.dualSpan
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have hgjNeZero := (Finset.mem_filter.1 hjs).2
    right
    rw [hValSmul, Algebra.smul_def, P.order_const_mul hC.existence3 hC.valZero hgjNeZero]
    have h2 := hi0Min j hjs
    have h3 : P.order3 (v j) ≠ P.order3 (v i0) := fun h => hji (hinj h)
    omega
  exact add_ne_zero_of_upperTail hC P ha hTailRest ((Finset.add_sum_erase _ (fun j => g j • v j) hi0Mem).trans (h1.trans hg))

theorem exists_order_set_card_eq_finrank (hC : FunctionFieldInputs) (P : Place5 L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.order3 q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.order3 q = j} := ⟨_, rfl⟩
  have hMemS : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.order3 q = j := by intro j; rw [hS]; rfl
  have hExistsMem : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.order3 q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (hMemS j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using hExistsMem
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply linearIndependent_of_distinct_orders hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.order3 (pick a) = P.order3 (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hTCard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have hMemFinset : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have hInduction : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.order3 w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.order3 w ∈ hfin.toFinset.filter (fun j => P.order3 w ≤ j) :=
          Finset.mem_filter.2 ⟨(hMemFinset _).2 ((hMemS _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have hValMem : P.order3 w ∈ S := (hMemS _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ hValMem
      have hcNe9 := hp0 _ hValMem
      have hbo := hpo _ hValMem
      have hmem : P.val (w / pick (P.order3 w)) • pick (P.order3 w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((hMemFinset _).2 hValMem))))
      have hw' : w - P.val (w / pick (P.order3 w)) • pick (P.order3 w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have hValQuotZero : P.order3 (w / pick (P.order3 w)) = 0 := by
        rw [P.order_div9 hC.existence3 hw0 hcNe9, hbo, sub_self]
      have hx := P.sub_val_upperTail hC.valMul (Or.inr hValQuotZero.ge : P.OrderAtLeast3 0 (w / pick (P.order3 w)))
      have hSubEq : w - P.val (w / pick (P.order3 w)) • pick (P.order3 w) =
          pick (P.order3 w) * (w / pick (P.order3 w) - algebraMap L K (P.val (w / pick (P.order3 w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have hTailSub : P.OrderAtLeast3 (P.order3 w + 1) (w - P.val (w / pick (P.order3 w)) • pick (P.order3 w)) := by
        rw [hSubEq]
        exact P.bounded_mul67 hC.existence3 (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.order3 w)) • pick (P.order3 w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.order3 w < P.order3 (w - P.val (w / pick (P.order3 w)) • pick (P.order3 w)) := by
        rcases hTailSub with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.order3 (w - P.val (w / pick (P.order3 w)) • pick (P.order3 w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.order3 w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.order3 w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(hMemFinset _).2 hValMem, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.order3 w)) • pick (P.order3 w)) +
          P.val (w / pick (P.order3 w)) • pick (P.order3 w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact hInduction _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((hMemFinset j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [hMemFinset, hMemS]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end DistinctOrders

theorem valuation_order_count_holds : ValuationGapGoal := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v hWitness hinj => DistinctOrders.linearIndependent_of_distinct_orders hC P v hWitness hinj, fun W _ => DistinctOrders.exists_order_set_card_eq_finrank hC P W⟩

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
