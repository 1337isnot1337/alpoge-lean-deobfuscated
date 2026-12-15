import P.Auxiliary.S.SubmodularityOfGroupHeights

open Finset AuxiliaryTheory

namespace PathHeight

variable {P V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : TensorValuation P)

-- Project 11 · P.M03577 · lines 22–44 · adapted
-- Use the labels themselves as the common index set. Repetition does not affect g.
theorem overlap {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → P} {y' : W → P} {w : U → P} {z : Z → P}
    (cover : Set.range w ⊆ Set.range y ∪ Set.range y')
    (shared : Set.range z ⊆ Set.range y ∩ Set.range y') :
    F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let S := univ.image y
  let T := univ.image y'
  have hs (p : P) : p ∈ S ↔ p ∈ Set.range y := by simp [S, Set.mem_range]
  have ht (p : P) : p ∈ T ↔ p ∈ Set.range y' := by simp [T, Set.mem_range]
  have common (i : Z) : z i ∈ S ∩ T := by
    rw [mem_inter, hs, ht]
    exact shared (Set.mem_range_self i)
  let L : (S ∪ T : Finset P) → P := Subtype.val
  let A : Finset (S ∪ T : Finset P) := univ.filter fun i => L i ∈ S
  let B : Finset (S ∪ T : Finset P) := univ.filter fun i => L i ∈ T
  have both (i : Z) : ∃ j ∈ A ∩ B, L j = z i := by
    obtain ⟨a, b⟩ := mem_inter.mp (common i)
    exact ⟨⟨_, mem_union_left _ a⟩, mem_inter.mpr
      ⟨mem_filter_univ _ |>.mpr a, mem_filter_univ _ |>.mpr b⟩, rfl⟩
  obtain ⟨j, hj, _⟩ := both (Classical.arbitrary Z)
  refine le_trans (add_le_add ?_ ?_) ((F.g_submodular L A B ⟨j, hj⟩).trans (add_le_add ?_ ?_))
  · apply F.g_mono_of_range_subset
    intro p hp
    have h : p ∈ S ∪ T := by rw [mem_union, hs, ht]; exact cover hp
    exact ⟨⟨⟨p, h⟩, mem_union.mpr ((mem_union.mp h).imp
      (mem_filter_univ _ |>.mpr) (mem_filter_univ _ |>.mpr))⟩, rfl⟩
  · apply F.g_mono_of_range_subset
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv, eq⟩ := both i
    exact ⟨⟨v, hv⟩, eq⟩
  · exact F.g_mono_of_range_subset (Set.range_subset_iff.mpr fun i =>
      (hs _).mp (mem_filter.mp i.2).2)
  · exact F.g_mono_of_range_subset (Set.range_subset_iff.mpr fun i =>
      (ht _).mp (mem_filter.mp i.2).2)

-- Inserting p between two old labels costs at most half the extra distance.
theorem detour {y : V → P} {w : W → P} {a b p : P}
    (ha : a ∈ Set.range y) (hb : b ∈ Set.range y)
    (hw : Set.range w ⊆ insert p (Set.range y)) :
    2 * (F.g w - F.g y) ≤ F.d a p + F.d p b - F.d a b := by
  have split : F.g w + F.d a b ≤ F.g y + F.g ![a, p, b] := by
    apply overlap F (z := ![a, b])
    · intro q hq
      rcases hw hq with rfl | h
      · exact .inr ⟨1, rfl⟩
      · exact .inl h
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨ha, ⟨0, rfl⟩⟩
      · exact ⟨hb, ⟨2, rfl⟩⟩
  linarith [F.two_g_triangle_le_perimeter a p b, F.d_comm b a]

theorem onShortestPath {y : V → P} {w : W → P} {a b p : P}
    (ha : a ∈ Set.range y) (hb : b ∈ Set.range y)
    (hw : Set.range w = insert p (Set.range y))
    (between : F.d a p + F.d p b = F.d a b) : F.g w = F.g y := by
  refine le_antisymm ?_ (F.g_mono_of_range_subset (hw ▸ Set.subset_insert p _))
  linarith [detour F ha hb hw.le]

-- Project 11 · P.M03577 · lines 53–75 · adapted
-- Closing the walk at each step makes the old closing edge the one we replace.
theorem closedWalk (n : ℕ) (v : ℕ → P) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, F.d (v i) (v (i + 1)) + F.d (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin 1 => v i) ≤ F.d (v 0) (v 0) :=
      F.g_mono_of_range_subset (Set.range_subset_iff.mpr fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.d_self] at h
    rw [sum_range_zero, F.d_self]
    linarith
  | succ n ih =>
    have step := detour F (y := fun i : Fin (n + 1) => v i)
      (w := fun i : Fin (n + 2) => v i) (a := v n) (p := v (n + 1)) (b := v 0)
      ⟨Fin.last n, rfl⟩ ⟨0, rfl⟩ (Set.range_subset_iff.mpr fun i => by
        induction i using Fin.lastCases with
        | last => exact .inl rfl
        | cast j => exact .inr ⟨j, rfl⟩)
    rw [sum_range_succ]
    linarith

end PathHeight
