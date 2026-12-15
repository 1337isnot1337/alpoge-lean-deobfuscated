/- Reading edition
Characterizes integer restrictions of edge-diagonal tensors through locally determined
integer weights, and proves edge dimension bounds are monotone in edge sizes and
multiplicative under tensor and iterated tensor products.
-/

module

public import P.Auxiliary.H.HeightBoundedIntegerRestriction

@[expose] public section

open Finset

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
  [DecidableEq E] {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)]
  [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def AgreeOnIncidentEdges (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop :=
  ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (AgreeOnIncidentEdges en v y y') := by
  unfold AgreeOnIncidentEdges; infer_instance

theorem contract_edge_diagonal_eq_sum (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    localApply T (edgeDiagonal en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if AgreeOnIncidentEdges en v w y then T v (x v) w else 0 := by
  simp only [localApply, edgeDiagonal, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Fintype.sum_eq_single fun e => z (en e false) e, mul_ite, mul_one, mul_zero]
  · refine if_congr ⟨fun h v e b hb => ?_, fun h e => (h _ e true rfl).symm⟩ rfl rfl
    subst hb; cases b
    exacts [rfl, (h e).symm]
  · exact fun y hy => if_neg fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem IntRestricts.exists_local_vertex_factors (h : IntRestricts S (edgeDiagonal en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y') ∧
      ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if AgreeOnIncidentEdges en v w y then T v x w else 0,
    fun v x y y' h => sum_congr rfl fun w _ => if_congr ?_ rfl rfl, fun x => ?_⟩
  · exact forall₃_congr fun e b hb => by rw [h e b hb]
  · simp [hT, contract_edge_diagonal_eq_sum]

theorem IntRestricts.of_local_vertex_factors [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y')
    (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    IntRestricts S (edgeDiagonal en A) := by
  let y₀ : ∀ e, A e := fun _ => Classical.arbitrary _
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  simp only [h, contract_edge_diagonal_eq_sum]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  have hw : AgreeOnIncidentEdges en v (fun e => if ∃ b, en e b = v then y e else y₀ e) y :=
    fun e b hb => if_pos ⟨b, hb⟩
  have h0 : ∀ e, (∀ b, en e b ≠ v) → (if ∃ b, en e b = v then y e else y₀ e) = y₀ e :=
    fun e he => if_neg fun ⟨b, hb⟩ => he b hb
  rw [Fintype.sum_eq_single (fun e => if ∃ b, en e b = v then y e else y₀ e), if_pos hw]
  · dsimp only
    rw [if_pos h0, ha v _ _ _ hw]
  intro w hw2
  by_cases hs : AgreeOnIncidentEdges en v w y
  · rw [if_pos hs, if_neg, Int.cast_zero]
    refine fun h0 => hw2 (funext fun e => ?_)
    split_ifs with he
    · obtain ⟨b, hb⟩ := he; exact hs e b hb
    · exact h0 e fun b hb => he ⟨b, hb⟩
  · rw [if_neg hs]

theorem IntRestricts.of_local_indexed_factors [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', AgreeOnIncidentEdges en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : IntRestricts S (edgeDiagonal en A) := by
  refine IntRestricts.of_local_vertex_factors (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hs => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf; exact ha _ _ _ _ hs
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    exact congrArg _ (prod_congr rfl fun f _ =>
      ((Fintype.prod_eq_single (loc f) fun v hVNeLoc => dif_neg (Ne.symm hVNeLoc)).trans (dif_pos rfl)).symm)

theorem edge_diagonal_of_fiber_card_prod_le {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    IntRestricts (edgeDiagonal (fun e' => en (r e')) A) (edgeDiagonal en B) := by
  have hφ : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e =>
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_pi]
      exact (prod_subtype (univ.filter fun e' => r e' = e) (by simp)
        fun e' => Fintype.card (A e')).symm.trans_le (h e)
  let φ := fun e => (hφ e).some
  refine IntRestricts.sub' (fun _ z e => φ e fun e' => z e'.1) fun z => ?_
  simp only [edgeDiagonal]
  refine if_congr ⟨fun hz e => congrArg (φ e) (funext fun e' => ?_), fun hz e' => ?_⟩ rfl rfl
  · have := hz e'.1
    rwa [e'.2] at this
  · exact congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩

theorem edge_diagonal_of_card_le (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) :
    IntRestricts (edgeDiagonal en A) (edgeDiagonal en B) :=
  edge_diagonal_of_fiber_card_prod_le id fun e => by simpa [filter_eq'] using h e

abbrev EdgeDimensionBound (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  IntRestricts S (edgeDiagonal en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem EdgeDimensionBound.topPath [Nonempty V] : EdgeDimensionBound en (0 : (∀ v, X v) → ℚ) n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨0, fun x => by simp [localApply, prod_eq_zero (mem_univ v)]⟩

theorem EdgeDimensionBound.one2 : EdgeDimensionBound en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  IntRestricts.sub' (fun _ _ _ => 0) fun _ => by simp [edgeDiagonal]

theorem EdgeDimensionBound.mono (h : EdgeDimensionBound en S n) (hn : ∀ e, n e ≤ n' e) : EdgeDimensionBound en S n' :=
  IntRestricts.trans h (edge_diagonal_of_card_le fun e => by simpa using hn e)

protected theorem EdgeDimensionBound.tensor2 {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : EdgeDimensionBound en S n) (h' : EdgeDimensionBound en T n') : EdgeDimensionBound en (tensor2 S T) fun e => n e * n' e :=
  ((IntRestricts.tensor2 h h').trans (IntRestricts.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
    simp only [AuxiliaryTheory.tensor2, edgeDiagonal, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one])).trans
    (edge_diagonal_of_card_le (A := fun e => Fin (n e) × Fin (n' e)) fun e => by simp)

protected theorem EdgeDimensionBound.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, EdgeDimensionBound en (S i) (n i)) : EdgeDimensionBound en (bigTensor S) fun e => ∏ i, n i e :=
  ((IntRestricts.bigTensor h).trans (IntRestricts.sub' (fun _ z e i => z i e) fun z => by
    simp only [bigTensor, edgeDiagonal, Fintype.prod_boole, funext_iff]
    exact if_congr forall_comm rfl rfl)).trans
    (edge_diagonal_of_card_le (A := fun e => ∀ i, Fin (n i e)) fun e => by simp)

end AuxiliaryTheory
