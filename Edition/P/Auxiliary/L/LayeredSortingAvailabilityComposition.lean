/- Reading edition
Composes sorting availability at two scales over layered indices, inducting over digit
rows to reduce key-consistency indicators, and finally reduces a deduction predicate to
sorted pair-consistency products.
-/

module

public import P.Auxiliary.P.PaddedSortingExtensionSpec

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

def SortingAvailable (N v h s a : ℕ) {X : Type} (P : (X → F) → LaurentPoly) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (equivC : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, HasLocalProductExpansion (fun p => binaryEncode fun b => x (p, equivC b)) (σ x)) ∧ GraphReduces s a (permuteRows σ) P

lemma sortingAvailable_of_le {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    SortingAvailable N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (pairConsistencyIndicator (J := Fin (2 * N)) (CodeBit := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ equivC hI hWitness => exists_sorting_permutation equivC hI hN hWitness

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → LaurentPoly}
  {P₂ : (X₂ → F) → LaurentPoly}

def blockSortedInput (σ : (Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv → F) → Equiv.Perm (Place2 (2 ^ h + B) β))
    (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (y : LayeredIndex G (2 ^ h + B) β × KeyPayloadIndex L h Kv) : F :=
  permuteRows σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def uncurryLayered {W : Type} (a : LayeredIndex G B β × W → F) (z : Control G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def globalPermuted {W : Type} (π : (Control G B × Fin (β + 1) × W → F) → Equiv.Perm (Control G B))
    (a : LayeredIndex G B β × W → F)
    (y : LayeredIndex G B β × W) : F := permuteRows π (uncurryLayered a) (y.1.1, y.1.2, y.2)

lemma graphReduces_blockSorted {σ : (Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv → F) → Equiv.Perm (Place2 (2 ^ h + B) β)}
    (H : GraphReduces s₁ a₁ (permuteRows σ) P₁) :
    GraphReduces ((G + 1) * s₁) ((G + 1) * a₁) (blockSortedInput (G := G) σ) (productCopies (Fin (G + 1)) P₁) := by
  refine ((H.abelianProd (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(dependsOnOneCoord_extended g y).reindex2 _, .coord3 _]
  simp only [productCopies, prod_boolIndicator]
  exact bool_indicator_congr ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma graphReduces_globalPermuted {W : Type} {π : (Control G B × Fin (β + 1) × W → F) → Equiv.Perm (Control G B)}
    (H : GraphReduces s₂ a₂ (permuteRows π) P₂) : GraphReduces s₂ a₂ (globalPermuted π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .coord3 _).congr fun x =>
    bool_indicator_congr ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_layeredInput_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (LayeredIndex G B β × KeyPayloadIndex L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma exists_consistency_reduction_rounds (H₁ : SortingAvailable (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : SortingAvailable ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (LayeredIndex G B β × KeyPayloadIndex L h Kv → F) → LaurentPoly,
      Reduces (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (productCopies (Fin r) (pair2 (productCopies (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, ActiveFibersConvex (r ≤ ·.1.1) x.curry → Φ x = indicator2 (IsKeyConsistent x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := exists_sorted_consistency_circuit (I := LayeredIndex G B β) (CodeBit := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (Reduces.of_dist_le2 p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := card_layeredInput_le (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (Place2 (2 ^ h + B) β) (KeyPayloadIndex L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (Control G (2 ^ h + B)) (Fin (β + 1) × KeyPayloadIndex L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((graphReduces_blockSorted (G := G) hσ).use ((graphReduces_globalPermuted hπ).use hL)).pair_assoc_left.product_copies_succ.mono
      (by linarith)
      (by linarith [card_layeredInput_le (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : SlotIndex2 ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (blockSortedInput σ x).curry (toLex (u, i))) (π (uncurryLayered (blockSortedInput σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (uncurryLayered (blockSortedInput σ x))⟩
    exact (hΦ (globalPermuted π (blockSortedInput σ x)) (P.spec.2 hx)).trans (bool_indicator_congr P.spec.1)

variable {J CodeBit : Type} [Fintype J] [Fintype CodeBit]

def layeredKeyPayload (f : LayeredIndex G B β → Option J) (f' : Fin L × Fin h → Option CodeBit)
    (x : J × (CodeBit ⊕ Kv) ⊕ Unit → F)
    (y : LayeredIndex G B β × KeyPayloadIndex L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma dependsOnOneCoord_embedTable (f : LayeredIndex G B β → Option J) (f' : Fin L × Fin h → Option CodeBit)
    (y : LayeredIndex G B β × KeyPayloadIndex L h Kv) :
    DependsOnOneCoord (layeredKeyPayload f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [layeredKeyPayload, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .coord3 _

lemma keyConsistent_embed_eq_deduction {f : LayeredIndex G B β → Option J} {f' : Fin L × Fin h → Option CodeBit}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (CodeBit ⊕ Kv) → F) :
    indicator2 (IsKeyConsistent (layeredKeyPayload f f' (Sum.elim x 0)).curry) = Deduction2 x := by
  refine bool_indicator_congr ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [layeredKeyPayload, hp, hq] using H p q (by simp [layeredKeyPayload, hp]) (by simp [layeredKeyPayload, hq])
      (fun t => by simp [layeredKeyPayload, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [layeredKeyPayload, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [layeredKeyPayload, hi, hj, hu] using e u

lemma deduction_reduction (H₁ : SortingAvailable (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : SortingAvailable ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hIndexJ : card J ≤ (G + 1) * (B + 1) * (β + 1)) (hWitness : card CodeBit + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    Reduces (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (Deduction2 (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (productCopies (Fin L) (pair2 (productCopies (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := exists_consistency_reduction_rounds H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := LayeredIndex G B β)
    (by simpa using hIndexJ)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option CodeBit) (β := Fin L × Fin h)
    (by simpa using hWitness)
  exact (hL.comp_extra_coord (layeredKeyPayload (Function.partialInv e) (Function.invFun e'))
    (dependsOnOneCoord_embedTable _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (keyConsistent_embed_eq_deduction (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
