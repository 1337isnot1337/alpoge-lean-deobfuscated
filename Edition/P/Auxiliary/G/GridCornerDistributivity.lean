/- Reading edition
In a modular lattice with ⊥, meets distribute over finite suprema of x i ⊓ y j for
antitone maps on linear orders via first-coordinate truncation and |s|+|t| induction.
-/

module

public import Mathlib

@[expose] public section

namespace AuxiliaryTheory.UltraproductLattice

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
  {x : α → L} {y : β → L}

def gridCorner (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem gridCorner_antitone (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    gridCorner x y q ≤ gridCorner x y p := inf_le_inf (hx h₁) (hy h₂)

open Classical in
noncomputable def truncate2 (a : α) (s : Finset (α × β)) : Finset (α × β) := s.image fun p => (max p.1 a, p.2)

theorem sup_inf_le_truncate_sup (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (gridCorner x y) ⊓ x a ≤ (truncate2 a s).sup (gridCorner x y) := by
  classical
  set R := (truncate2 a s).sup (gridCorner x y)
  have hR : ∀ p ∈ s, gridCorner x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hGridCornerLeR : ∀ p ∈ s, a ≤ p.1 → gridCorner x y p ≤ R := fun p hp h => by
    have := hR p hp
    rwa [max_eq_left h] at this
  have hRLeXa : R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right ..))
  rcases (s.filter fun p => p.1 < a).eq_empty_or_nonempty with h | h
  · exact inf_le_of_left_le (Finset.sup_le fun p hp => hGridCornerLeR p hp (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp)))
  obtain ⟨p₀, hp₀, hSndMinBelow⟩ := Finset.exists_min_image _ Prod.snd h
  rw [Finset.mem_filter] at hp₀
  have hs : s.sup (gridCorner x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
    rcases le_or_gt a p.1 with h | h
    · exact le_sup_of_le_left (hGridCornerLeR p hp h)
    · exact le_sup_of_le_right (inf_le_of_right_le (hy (hSndMinBelow p (Finset.mem_filter.2 ⟨hp, h⟩))))
  calc s.sup (gridCorner x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
    _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hRLeXa
    _ ≤ R := sup_le le_rfl <| le_trans (by rw [max_eq_right hp₀.2.le, inf_comm]; rfl) (hR p₀ hp₀.1)

def cornerDistribUpTo (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) →
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem cornerDistrib_step_of_le (ih : cornerDistribUpTo x y z n) {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) {u v : α × β} (hu : u ∈ s) (hWitness : v ∈ t)
    (huv : gridCorner x y v ≤ gridCorner x y u) : s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z := by
  classical
  have hcard := Finset.card_erase_add_one hWitness
  rw [← Finset.insert_erase hWitness, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)),
    inf_comm]
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hWitness))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem cornerDistrib_step_of_fst_le (hx : Antitone x) (hy : Antitone y) (ih : cornerDistribUpTo x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (hWitness : v ∈ t) (huv : u.1 ≤ v.1) (hvFstMin : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z := by
  classical
  have ht : t.sup (gridCorner x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hvFstMin q hq))
  have hInfSupLe : s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ (truncate2 v.1 s).sup (gridCorner x y) ⊓ t.sup (gridCorner x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (sup_inf_le_truncate_sup hx hy s v.1)) inf_le_right
  have hcard : (truncate2 v.1 s).card ≤ s.card := Finset.card_image_le
  have H' : ∀ p ∈ truncate2 v.1 s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (inf_le_inf_right _ (hx (le_max_left ..)))).trans (H p hp q hq)
  have hu' : (v.1, u.2) ∈ truncate2 v.1 s := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hInfSupLe.trans ?_
  rcases le_total u.2 v.2 with h | h
  · exact cornerDistrib_step_of_le ih (by omega) H' hu' hWitness (gridCorner_antitone hx hy le_rfl h)
  · rw [inf_comm]
    exact cornerDistrib_step_of_le ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H' p hp q hq)) hWitness hu'
      (gridCorner_antitone hx hy le_rfl h)

theorem cornerDistrib_all (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : cornerDistribUpTo x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, huMin⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hWitness, hFstMin⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact cornerDistrib_step_of_fst_le hx hy ih hn H hu hWitness h hFstMin
    · rw [inf_comm]
      exact cornerDistrib_step_of_fst_le hx hy ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H p hp q hq)) hWitness hu h huMin

omit [OrderBot L] [IsModularLattice L] in
theorem gridCorner_inf (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    gridCorner x y p ⊓ gridCorner x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) := by
  rw [hx.map_sup, hy.map_sup, gridCorner, gridCorner, inf_inf_inf_comm]

theorem sup_inf_sup_eq_prod_sup (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  simp only [← gridCorner_inf hx hy]
  refine le_antisymm (cornerDistrib_all hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · exact Finset.le_sup (f := fun q : (α × β) × α × β => gridCorner x y q.1 ⊓ gridCorner x y q.2)
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    exact inf_le_inf (Finset.le_sup (f := gridCorner x y) hq.1) (Finset.le_sup (f := gridCorner x y) hq.2)

end AuxiliaryTheory.UltraproductLattice
