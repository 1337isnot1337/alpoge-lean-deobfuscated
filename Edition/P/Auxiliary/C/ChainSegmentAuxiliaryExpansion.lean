/- Reading edition
Bounds active slot counts per row by eight per chain step, injectively places slots into
auxiliary coordinates, and rewrites a product of segment gadgets as a constrained sum over
filled auxiliary vertex assignments.
-/

module

public import P.Auxiliary.G.GuardedTriBitEncodingPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2
variable {𝓦 : LocalFunctionFamily} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma row_width_le_eight (row s) : sideSharedArity row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [sideSharedArity]

def activeSlot (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < sideSharedArity row (st t.1)
def blockEntry {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def segmentProduct (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → LaurentPoly) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : LaurentPoly :=
  indicator2 ok * ∏ j : Fin z, if j < c then ψ (st j) (blockEntry cl j x) else 1
def vertexFactor (A : SideFactorFamily 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : LaurentPoly :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (row_width_le_eight ..)))))
  else 1
def auxSupport (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def auxConsistent {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (sideVertex row s true) (.inr (false, p)) = w (sideVertex row s false) (.inl (cl (sideVertex row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma count_active_slot_eq_sum : countSatisfying (activeSlot row c st) = ∑ j : Fin z, if j < c then sideSharedArity row (st j) else 0 := by
  rw [count_prod2]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [activeSlot, h, count_eq_card_filter, Fin.card_filter_val_lt, row_width_le_eight]
lemma sum_ite_lt_const (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma count_active_slot_le (hc : c ≤ z) : countSatisfying (activeSlot row c st) ≤ 8 * c := by
  rw [count_active_slot_eq_sum, ← sum_ite_lt_const hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [row_width_le_eight .., le_rfl]
lemma exists_row_count_relation (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ countSatisfying (activeSlot true c st) + J = 8 * c ∧
    countSatisfying (activeSlot false c st) = 3 * c + 5 * J + 5 * countSatisfying fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨countSatisfying fun j : Fin z => j < c ∧ st j = .inl true,
    (count_mono2 fun j h => h.1).trans (by rw [count_eq_card_filter, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [count_active_slot_eq_sum] <;> simp only [count_eq_sum_indicator, mul_sum, ← sum_ite_lt_const hc 8, ← sum_ite_lt_const hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, sideSharedArity]

variable (row c st) in
abbrev SlotIndex2 := Σ j : {j : Fin z // j < c}, Fin (sideSharedArity row (st j))
def boxCoord (t : SlotIndex2 row c st) : Fin z := .ofNat z (growthRate (activeSlot row c st) (t.1, t.2.castLE (row_width_le_eight ..)))
lemma box_coord_eq_rank_and_lt_card (hc : 8 * c ≤ z) (t : SlotIndex2 row c st) :
    boxCoord t = growthRate (activeSlot row c st) (t.1, t.2.castLE (row_width_le_eight ..)) ∧ boxCoord t < countSatisfying (activeSlot row c st) := by
  have h : growthRate (activeSlot row c st) (t.1, t.2.castLE (row_width_le_eight ..)) < countSatisfying (activeSlot row c st) :=
    rank_lt_card ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((count_active_slot_le (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma position_injective (hc : 8 * c ≤ z) : (boxCoord : SlotIndex2 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (rank_injective (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((box_coord_eq_rank_and_lt_card hc _).1.symm.trans ((congrArg Fin.val e).trans (box_coord_eq_rank_and_lt_card hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma exists_position_iff_lt (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : SlotIndex2 row c st, boxCoord t = p) ↔ p < countSatisfying (activeSlot row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (box_coord_eq_rank_and_lt_card hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := exists_rank_eq h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((box_coord_eq_rank_and_lt_card hc _).1.trans e)⟩

def fillSegmentVertices (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : SlotIndex2 row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend boxCoord θ 0 u.2)
      (if u.2 < c * 4 then x (sideVertex row (v = 2) false) (cl (sideVertex row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma fill_injective (hc : 8 * c ≤ z) : (fillSegmentVertices cl x : (SlotIndex2 row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [fillSegmentVertices, (position_injective hc).extend_apply] using congrFun (congrFun e 0) (true, boxCoord t)
lemma fill_eq_zero_off_support (hc : 8 * c ≤ z) (θ : SlotIndex2 row c st → 𝓦.W) (v u)
    (h : ¬ auxSupport c (countSatisfying (activeSlot row c st)) v u) :
    fillSegmentVertices cl x θ v u = 0 := by
  unfold fillSegmentVertices
  by_cases hWitness : v = 0 ∨ v = 2
  · rw [if_pos hWitness]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨hWitness, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨hWitness, (exists_position_iff_lt hc p).1 hp⟩
  · exact if_neg hWitness
lemma fill_consistent (θ : SlotIndex2 row c st → 𝓦.W) :
    auxConsistent row c (countSatisfying (activeSlot row c st)) cl fun v => Sum.elim (x v) (fillSegmentVertices cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [fillSegmentVertices, sideVertex, hp], fun p _ => by simp [fillSegmentVertices]⟩
lemma exists_fill_eq (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (hInactiveZero : ∀ v u, ¬ auxSupport c (countSatisfying (activeSlot row c st)) v u → y v u = 0)
    (hConsistent2 : auxConsistent row c (countSatisfying (activeSlot row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : SlotIndex2 row c st → 𝓦.W, fillSegmentVertices cl x θ = y := by
  refine ⟨fun t => y 0 (true, boxCoord t), funext fun v => funext fun u => ?_⟩
  by_cases hl : auxSupport c (countSatisfying (activeSlot row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [fillSegmentVertices, sideVertex, hp] using (hConsistent2.1 false p hp).symm
      · simpa [fillSegmentVertices, sideVertex, hp] using (hConsistent2.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < countSatisfying (activeSlot row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (exists_position_iff_lt hc p).2 hp
      · simp [fillSegmentVertices, (position_injective hc).extend_apply]
      · simpa [fillSegmentVertices, (position_injective hc).extend_apply] using hConsistent2.2 _ hp
  · rw [fill_eq_zero_off_support hc _ v u hl, hInactiveZero v u hl]

variable {A : SideFactorFamily 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → LaurentPoly}
lemma prod_vertex_factor_fill (hc : 8 * c ≤ z) (θ : SlotIndex2 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, vertexFactor A row c cl v j (st j) (fun i => growthRate (activeSlot row c st) (j, i))
      (Sum.elim (x v) (fillSegmentVertices cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => blockEntry cl j x (sideVertex row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [vertexFactor, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, fillSegmentVertices, blockEntry, sideVertex, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (position_injective hc).extend_apply θ 0 ⟨j, i⟩

def optionVertexFactor (A : SideFactorFamily 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → LaurentPoly :=
  j.elim (fun _ => indicator2 ok) fun j => vertexFactor A row c cl v j (st j) fun i => growthRate (activeSlot row c st) (j, i)

lemma segment_product_eq_sum (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : segmentProduct ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, indicator2 (∀ u, ¬ auxSupport c (countSatisfying (activeSlot row c st)) v u → y v u = 0) *
        ∏ j, optionVertexFactor A row c cl st ok v j (Sum.elim (x v) (y v))) *
      indicator2 (auxConsistent row c (countSatisfying (activeSlot row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hOkDepends : ok
  · rw [segmentProduct, AuxiliaryTheory.SignedSumProduct.bool_indicator_of_true hOkDepends, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← sum_prod_sigma]
    refine Fintype.sum_of_injective (fillSegmentVertices cl x) (fill_injective hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra hNonzero
      exact hy (exists_fill_eq hc (fun v => AuxiliaryTheory.SignedSumProduct.of_indicator_ne_zero (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNonzero) v (mem_univ v))))
        (AuxiliaryTheory.SignedSumProduct.of_indicator_ne_zero (right_ne_zero_of_mul hNonzero)))
    · simp only [AuxiliaryTheory.SignedSumProduct.bool_indicator_of_true (fill_consistent θ), AuxiliaryTheory.SignedSumProduct.bool_indicator_of_true (fill_eq_zero_off_support hc θ _),
        mul_one, one_mul, optionVertexFactor, Fintype.prod_option,
        Option.elim_none, Option.elim_some, AuxiliaryTheory.SignedSumProduct.bool_indicator_of_true hOkDepends]
      simp only [← prod_vertex_factor_fill hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [segmentProduct, optionVertexFactor, Fintype.prod_option, AuxiliaryTheory.SignedSumProduct.bool_indicator_of_false hOkDepends]

lemma segment_product_decomposition (hA : ∀ s side, 𝓦.FieldInequalityAt _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (sideVertex row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    HasLocalAuxiliaryExpansion (U := Bool × Fin z) (52 * c + 4) (segmentProduct ψ c cl st ok) (auxConsistent row c (countSatisfying (activeSlot row c st)) cl)
      (auxSupport c (countSatisfying (activeSlot row c st))) (optionVertexFactor A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => segment_product_eq_sum h hc ok⟩
  · rcases j with _ | j
    · by_cases hOkDepends : ok
      exacts [𝓦.constantLift _ (.inr (AuxiliaryTheory.SignedSumProduct.bool_indicator_of_true hOkDepends)), 𝓦.constantLift _ (.inl (AuxiliaryTheory.SignedSumProduct.bool_indicator_of_false hOkDepends))]
    · unfold optionVertexFactor vertexFactor
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact LocalFunctionFamily.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.constantLift 1 (.inr rfl)
  · have h1 : countSatisfying (auxSupport (z := z) c (countSatisfying (activeSlot row c st)) v) ≤ 12 * c := by
      rw [count_prod2, Fintype.sum_bool]
      refine (add_le_add (count_mono2 fun p h => h.2) (count_mono2 fun p h => h.2)).trans ?_
      have := count_active_slot_le (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, count_eq_card_filter, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : countSatisfying (fun j => optionVertexFactor A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [count_eq_sum_indicator, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (sum_ite_lt_const (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma prod_stage_cost_eq_segment_product (κ : Fin z → TriBits) : ∏ j : Fin z, stageCost (fun s => ψ s (blockEntry cl j x)) (j < c) (κ j) =
    segmentProduct ψ c cl (fun j => centeredMatrixOfCode (κ j)) (∀ j : Fin z, isValidAct (j < c) (κ j)) x := by
  simp only [stageCost, segmentProduct, prod_mul_distrib, prod_boolIndicator]

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
