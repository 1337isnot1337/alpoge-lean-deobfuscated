/- Reading edition
Proves scalar, sum and product expansion rules for grid contraction of tensors, defines
edge weights that localize product contractions, and shows integral restriction of pushed
contractions.
-/

module

public import P.Auxiliary.E.EdgeDiagonalTensorRestrictions
public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem gridContraction_smul_prod (c : ImportedHeightTransferSite g → ℚ) (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => c s • B s) = (∏ s, c s) • gridContraction2 B := by
  funext x
  simp [gridContraction2, prod_mul_distrib, mul_sum]

theorem gridContraction_sum_expand {ι : ImportedHeightTransferSite g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (CellSide → Q) → ℚ)
    (x : Compatibility g → Q) :
    gridContraction2 (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, gridContraction2 (fun s => B s (i s)) x := by
  simp only [gridContraction2, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def edgeWeight (a : ImportedHeightTransferSite g → CellSide → Q → ℤ) (x : Compatibility g → Q) (j : GridEdge g) : ℤ :=
  ∑ t : Q, if ∀ p, boundaryEdge p = j → t = x p then ∏ s, ∏ l, if cellEdge s l = j then a s l t else 1 else 0

theorem gridContraction_prod_eq_prod_edgeWeight (a : ImportedHeightTransferSite g → CellSide → Q → ℤ) (x : Compatibility g → Q) :
    gridContraction2 (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (edgeWeight a x j : ℚ) := by
  simp only [edgeWeight, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, gridContraction2]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (GridEdge g)))]

theorem edgeWeight_congr {a a' : ImportedHeightTransferSite g → CellSide → Q → ℤ} {x x' : Compatibility g → Q} {j : GridEdge g}
    (ha : ∀ s l, cellEdge s l = j → a s l = a' s l) (hx : ∀ p, boundaryEdge p = j → x p = x' p) :
    edgeWeight a x j = edgeWeight a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def sizeProductEquiv {E : Type} (sz : ImportedHeightTransferSite g → E → ℕ) :
    (∀ w : ImportedHeightTransferSite g × E ⊕ Compatibility g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (Compatibility g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem intRestricts_push_gridContraction {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → CellSide) (R : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (sz : ImportedHeightTransferSite g → E → ℕ)
    (hAtomCount2 : ∀ s i, 0 < sz s i) (hR : ∀ s, IntRestricts (R s) (edgeDiagonal en fun i => Fin (sz s i)))
    (π : GridEdge g → Λ) (hm : Compatibility g → Λ) :
    IntRestricts (push hm (gridContraction2 R))
      (edgeDiagonal (E := ImportedHeightTransferSite g × E ⊕ Compatibility g)
        (Sum.elim (fun w b => π (cellEdge w.1 (en w.2 b))) fun e b => cond b (hm e) (π (boundaryEdge e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : ImportedHeightTransferSite g × E ⊕ Compatibility g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, hAtomCount2 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).exists_local_vertex_factors
  refine IntRestricts.of_local_indexed_factors (Sum.elim π hm)
    (Sum.elim (fun j _ y => edgeWeight (fun s l t => a s l t ((sizeProductEquiv sz y).1 s))
      (sizeProductEquiv sz y).2 j) fun p x y => if (sizeProductEquiv sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact edgeWeight_congr (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (sizeProductEquiv sz y).2 p = (sizeProductEquiv sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (sizeProductEquiv sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, gridContraction_sum_expand]
    refine sum_congr rfl fun index _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [gridContraction_prod_eq_prod_edgeWeight (fun s l t => a s l t (index s))]
    · intro otherFn hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end TensorWordExpansion

end AuxiliaryTheory
