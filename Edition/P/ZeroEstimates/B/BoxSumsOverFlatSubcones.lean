/- Reading edition
Closure keeps every partial sum in the flat subcone, where box addition
is associative. Inserting one index at a time then splits the sum across
a disjoint union and transports it along an embedding. For a product of
finite types, split off one fiber at a time. The embedding identifies its
sum with the inner sum over the first coordinate.
-/

module

public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X}

theorem boxSum_mem (h : FlatSubcone K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    coneSum s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro hListInCone
      exact h.box _ (hListInCone a (List.mem_cons_self ..)) _ (ih fun x hx => hListInCone x (List.mem_cons_of_mem _ hx))
  unfold coneSum
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem boxSum_empty {σ : Type} (u : σ → X) : coneSum (∅ : Finset σ) u = 0 := by
  unfold coneSum
  simp

theorem boxSum_union (h : FlatSubcone K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : coneSum (s ∪ s') u = coneSum s u ⊞₂ coneSum s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, boxSum_empty, zero_box]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hInsertedOutsideRight : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact hInsertedOutsideRight hm
    rw [Finset.insert_union, finset_box_sum_insert_of_flat h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', finset_box_sum_insert_of_flat h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : coneSum s u ∈ K := boxSum_mem h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : coneSum s' u ∈ K := boxSum_mem h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.box_assoc2 hua hs hs').symm

theorem boxSum_map (h : FlatSubcone K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : coneSum (s.map e) u = coneSum s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, boxSum_empty, boxSum_empty]
  | @insert a s ha ih =>
    have hImageOutsideMap : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, finset_box_sum_insert_of_flat h hImageOutsideMap (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      finset_box_sum_insert_of_flat h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem boxSum_prod (h : FlatSubcone K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    coneSum Finset.univ u = coneSum Finset.univ fun i => coneSum Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, coneSum (Finset.univ ×ˢ t) u = coneSum t fun i => coneSum Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, boxSum_empty, boxSum_empty]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, boxSum_union h hd (fun k _ => hu k), ih, Finset.product_singleton, boxSum_map h _ _ (fun k _ => hu k),
        finset_box_sum_insert_of_flat h hi (fun j _ => boxSum_mem h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end ZeroEstimates
