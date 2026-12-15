/- Reading edition
Shows batched box representations survive pointwise splitting, zero factors, left
multiplication and weight changes. Also proves Hamming weight identities, an involution
orbit sum formula, and a factorization of tagged pair consistency.
-/

module

public import P.Auxiliary.P.PairedFlagTransfer

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : GadgetParams} {X A TriBits : Type} [Fintype A] [Fintype TriBits] {f : X → LaurentPoly}
  {f' : X → A → LaurentPoly} {n : X → A → Bool → ℕ}
lemma orbit_factor_expansion (h : ∀ x, batchedBoxRep D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    batchedBoxRep D i p u m f f' n :=
  fun x => h x ()
lemma batched_box_rep_at (h : batchedBoxRep D i p u m f f' n) (x : X) :
    batchedBoxRep D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma batched_box_rep_of_zero (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : batchedBoxRep D i p u m f f' n :=
  ((batchedBoxRep.const (f := fun _ : X => (0 : LaurentPoly)) (m := 0) (fun _ => VarsInRange.topPath) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma batched_box_rep_mul_left (h : batchedBoxRep D i p u m f f' n) (M : X → LaurentPoly) (he : ∀ x, VarsInRange 0 i (M x))
    (hn : ∀ x, norm2 D (M x) ≤ 2 ^ m') :
    batchedBoxRep D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.weighted_sum2 (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma batched_box_rep_congr_weight (h : batchedBoxRep D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    batchedBoxRep D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma batched_box_rep_add_weight_flags {f' : X → (A → F) → LaurentPoly} {g : X → (A → F) → Bool × TriBits → F}
    (h : batchedBoxRep D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    batchedBoxRep D i p u m f (fun x (a : A ⊕ Bool × TriBits → F) =>
      indicator2 ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [sum_sum_elim]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma sum_invariant_assignments_eq_orbits (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → LaurentPoly) (f : J → V → LaurentPoly) :
    ∑ u : J → V, G (fun j => u j) * (indicator2 (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [bool_indicator_of_false, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [bool_indicator_of_true fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma weight_eq_sum_single_bit_encodings (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma wt_sum_type (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [weight_eq_sum_single_bit_encodings, Fintype.sum_sum_type]
lemma weight_prod_eq_sum_weights (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [weight_eq_sum_single_bit_encodings, Fintype.sum_prod_type]
lemma sum_wt_comm (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [weight_eq_sum_single_bit_encodings]
  exact sum_comm
lemma wt_zero : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma weaken_factorial_parameter (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (indexMap10 : J → K)
def extend5 (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => indicator2 (κ = indexMap10 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma tagged_pair_consistency_eq_prod {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, indexMap10 (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (indexMap10 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    pairConsistencyIndicator (extend5 e indexMap10 y) = ∏ κ, pairConsistencyIndicator fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine pair_indicator_eq_prod_of_embedding (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨indexMap10 j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [extend5, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact indicator_eq_one_iff.1 (q.symm.trans (bool_indicator_of_true trivial))
  · simp only [extend5, Sum.elim_inl, Sum.elim_inr]
    rw [extend_zero_eq_iff]
    simp [Sum.forall, hk]
lemma tagging_depends_on_one_coord {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, DependsOnOneCoord (y · p)) (p) :
    DependsOnOneCoord fun z => extend5 e indexMap10 (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [extend5, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [DependsOnOneCoord.const _, h (j, .inl (.inr t))]
    · simp only [extend5, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact DependsOnOneCoord.const _
  · exact h (j, .inr v)
end

lemma tagged_pair_consistency_sum_type {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    pairConsistencyIndicator (extend5 e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, pairConsistencyIndicator fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, pairConsistencyIndicator fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (tagged_pair_consistency_eq_prod e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end AuxiliaryTheory.SignedSumProduct.TaggedPairConsistency
