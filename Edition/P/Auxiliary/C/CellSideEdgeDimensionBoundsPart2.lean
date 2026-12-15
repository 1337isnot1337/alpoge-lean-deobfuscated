/- Reading edition
Enumerates the four cell sides and proves edge dimension bounds for paired cell sides,
with exponents given by powers of the alphabet size, using fiber counting over side
assignments.
-/

module

public import P.Auxiliary.E.EdgeDiagonalTensorRestrictions
public import P.Auxiliary.C.CellSideEmbeddingConstruction

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem forall_cellSide_iff {p : CellSide → Prop} :
    (∀ l, p l) ↔ p (orderedCellSides 0) ∧ p (orderedCellSides 1) ∧ p (orderedCellSides 2) ∧ p (orderedCellSides 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, orderedCellSides] <;> tauto

private theorem hReduction7 {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem edgeDimensionBound_diagonalIndicator :
    EdgeDimensionBound pairedCellSide (diagonalIndicator (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine IntRestricts.trans ?_ (edge_diagonal_of_fiber_card_prod_le (en := pairedCellSide) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (hReduction7 _ ![1, 1, 1, 0] (by decide)))
  refine IntRestricts.sub' (fun _ a _ => a) fun x => ?_
  unfold diagonalIndicator edgeDiagonal
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (orderedCellSides 0) :=
    forall_cellSide_iff.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem edgeDimensionBound_of_integral [Nonempty Y] {T : (CellSide → Y) → ℚ} (hT : Integral T) :
    EdgeDimensionBound pairedCellSide T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine IntRestricts.trans (IntRestricts.of_local_indexed_factors (en := fun e => pairedCellSide (![0, 1, 2, 2] e)) (A := fun _ => Y)
    orderedCellSides (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (edge_diagonal_of_fiber_card_prod_le (en := pairedCellSide) (A := fun _ => Y) ![0, 1, 2, 2]
      (hReduction7 _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (orderedCellSides 1), x (orderedCellSides 2), x (orderedCellSides 2), x (orderedCellSides 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end TensorWordExpansion

end AuxiliaryTheory
