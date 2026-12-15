/- Reading edition
Builds for injective points bᵢ a nearest-predecessor map under an ultrametric valuation,
proving ordering properties, telescoping cluster sums, a sibling uniqueness property, and
a summation-by-parts rearrangement for weights summing to zero.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.UltrametricPredecessorTree

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem valuation_sub_le_max3 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem val_sub_eq_right_of_lt {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem val_sub_eq_left_of_lt {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem val_sub_pos_of_ne (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem exists_nearest_predecessor (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have hSNonempty : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨jMin, hjMem3, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) hSNonempty
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have hTNonempty : T.Nonempty := ⟨jMin, Finset.mem_filter.2 ⟨hjMem3, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem hTNonempty)
    refine ⟨T.min' hTNonempty, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure IsNearestPredecessor (p : Fin s → Fin s) : Prop where
  hPredecessor : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  controlled_approx_of_same_point : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  hMinimal27 : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem IsNearestPredecessor.proveSizeBound (hp : IsNearestPredecessor β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.hPredecessor i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem IsNearestPredecessor.pred_lt_of_ne (hp : IsNearestPredecessor β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.proveSizeBound i) h

theorem IsNearestPredecessor.index_le_of_mem_parent_ball (hp : IsNearestPredecessor β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra hLinIndep
  have hli := not_le.1 hLinIndep
  have h1 := hp.controlled_approx_of_same_point i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem IsNearestPredecessor.parent_le_of_dist_le_parent_dist (hp : IsNearestPredecessor β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.hMinimal27 i q hq (le_antisymm h (hp.controlled_approx_of_same_point i q hq))
  · exact (hp.proveSizeBound i).trans hq

theorem IsNearestPredecessor.mem_parent_ball_iff_parent_mem (hp : IsNearestPredecessor β b p) {i l : Fin s} (hNe67 : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.index_le_of_mem_parent_ball h) hNe67
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.controlled_approx_of_same_point l i hi).trans_lt h
    exact (valuation_sub_le_max3 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.index_le_of_mem_parent_ball h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine val_sub_eq_left_of_lt β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have hiEqPl : i = p l := le_antisymm (hp.index_le_of_mem_parent_ball h) (hp.hMinimal27 l i hi he.symm)
    subst hiEqPl
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.pred_lt_of_ne hpp
    have hPPlLt : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (valuation_sub_le_max3 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.hMinimal27 l _ hPPlLt (le_antisymm hle (hp.controlled_approx_of_same_point l _ hPPlLt))
    exact absurd h3 (not_le.2 hq)

theorem IsNearestPredecessor.sum_cluster_telescopes (hp : IsNearestPredecessor β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.hPredecessor l with hl | ⟨hl, hNotLt8⟩
  · have hFilterEq : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hNe67 : i = l
      · subst hNe67
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact val_sub_pos_of_ne β b hb hl.ne
      · rw [hp.mem_parent_ball_iff_parent_mem hNe67 hl]
        simp [hNe67]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.index_le_of_mem_parent_ball h) (not_le.2 hl)
    rw [hFilterEq, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (hNotLt8 z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.index_le_of_mem_parent_ball h).lt_or_eq with h' | h'
      · exact hNotLt8 i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem IsNearestPredecessor.sum_mul_eq_sum_parent_sub_mul_ball_sum (hp : IsNearestPredecessor β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.sum_cluster_telescopes hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem IsNearestPredecessor.exists_unique_sibling (hp : IsNearestPredecessor β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have hGapPos : 0 < β (b i - b (p i)) := val_sub_pos_of_ne β b hb hi
  have hlMem : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact hGapPos
  obtain ⟨j, hjMem, hjMin⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, hlMem⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjMem hjMin
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (val_sub_eq_right_of_lt β (hjl.trans_eq hl.symm)).trans hl
  have hGapLe : β (b i - b j) ≤ β (b i - b (p i)) :=
    (valuation_sub_le_max3 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have hjNePi : j ≠ p i := by
    intro e
    rw [e, hl] at hjMem
    exact lt_irrefl _ hjMem
  have hPiLt : p i < j := lt_of_le_of_ne (hp.parent_le_of_dist_le_parent_dist hGapLe) (Ne.symm hjNePi)
  have hGapBound : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (hjMin j' h) (not_le.2 hj')
    rw [val_sub_eq_right_of_lt β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.hPredecessor j with h | ⟨_, h⟩
    · exact h
    · exact absurd hPiLt (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.controlled_approx_of_same_point j _ hPiLt) (hGapBound _ hpj)
  have hParentEq : p j = p i := by
    refine le_antisymm (hp.hMinimal27 j _ hPiLt (hjm.trans hdj.symm)) (hp.parent_le_of_dist_le_parent_dist ?_)
    exact (valuation_sub_le_max3 β _ (b j) _).trans (max_le hGapLe hdj.le)
  refine ⟨j, hParentEq, hjm, hjMem, fun j' hjMem2 hj' => ?_⟩
  have hBetaLt4 : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hBetaEq4 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (val_sub_eq_right_of_lt β (hBetaLt4.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.controlled_approx_of_same_point j' j h
    rw [hjMem2, hBetaEq4] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (valuation_sub_le_max3 β _ (b l) _).trans_lt (max_lt hBetaLt4 hjMem)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (hjMin j' hj') (not_le.2 h)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.UltrametricPredecessorTree

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

theorem predecessor_tree_exists : ParentTreeStep := by
  unfold ParentTreeStep ParentTreeDecomposition
  intro k _ β s b hb
  choose p hA hB hC using UltrametricPredecessorTree.exists_nearest_predecessor β b
  have hp : UltrametricPredecessorTree.IsNearestPredecessor β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.sum_mul_eq_sum_parent_sub_mul_ball_sum hb u r hr, fun i hi l hl => hp.exists_unique_sibling hb hi hl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
