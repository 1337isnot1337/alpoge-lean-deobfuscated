/- Reading edition
Defines the partial shift of a binary vector on a coordinate set and bounds circuit sizes
for indicators asserting shifted table lookups and transposed index consistency, given
single-coordinate dependence of inputs.
-/

module
public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

def partialShift {l : ℕ} (L : Finset (Fin l)) (s : BinaryVector l) : BinaryVector l := ∑ i ∈ L, Pi.single i (s i)

private lemma dependsOnOneCoord_comp_inl {ι B : Type} {f : (ι → F) → F} (h : DependsOnOneCoord f) : DependsOnOneCoord fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma dependsOnOneCoord_proj {ι : Type} (i : ι) : DependsOnOneCoord fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma representable_partial_shift_check {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BinaryVector l} {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F},
      (∀ i, DependsOnOneCoord (s · i)) → (∀ p, DependsOnOneCoord (u · p)) → (∀ k, DependsOnOneCoord (v · k)) →
      hasSizeBound (129 * #L * card (BinaryVector l × Q) + card K) fun x =>
        indicator2 (∀ k, v x k = u x ((r k).1 + partialShift L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu hWitness
    refine (indicator_forall fun k => atom_relation (hWitness k) (hu (r k)) (hWitness k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [partialShift]
  | @insert i L hi ih =>
    intro ι s u v hs hu hWitness
    have hBinaryFamilyBound : hasSizeBound (card (BinaryVector l × Q) * 128) fun y : ι ⊕ (BinaryVector l × Q) → F =>
        indicator2 (∀ p : BinaryVector l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      indicator_forall fun p => circuit_four_input_pred (dependsOnOneCoord_proj (Sum.inr p : ι ⊕ (BinaryVector l × Q))) (dependsOnOneCoord_comp_inl (hs i)) (dependsOnOneCoord_comp_inl (hu p)) (dependsOnOneCoord_comp_inl (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := indicator_and hBinaryFamilyBound (ih (ι := ι ⊕ (BinaryVector l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => dependsOnOneCoord_comp_inl (hs j))
      (fun p => dependsOnOneCoord_proj (Sum.inr p : ι ⊕ (BinaryVector l × Q))) (fun k => dependsOnOneCoord_comp_inl (hWitness k)))
    refine of_size_le (elim_unique_witness (q := fun x => ∀ k, v x k = u x ((r k).1 + partialShift (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : partialShift (insert i L) (s x) = partialShift L (s x) + Pi.single i (s x i) := by
        rw [partialShift, partialShift, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases zmod2_eq_zero_or_one (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases zmod2_eq_zero_or_one (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma representable_shift_check {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) {s : (ι → F) → BinaryVector l}
    {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, DependsOnOneCoord (s · i)) (hu : ∀ p, DependsOnOneCoord (u · p))
    (hWitness : ∀ k, DependsOnOneCoord (v · k)) :
    hasSizeBound (129 * l * card (BinaryVector l × Q) + card K) fun x => indicator2 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [partialShift, Finset.univ_sum_single] using representable_partial_shift_check r Finset.univ hs hu hWitness

lemma translated_shift_check {l T : ℕ} (τ : BinaryVector l → BinaryVector T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) :
    hasTranslationInvariantSize (card (BinaryVector l × Q) + ((129 * l * card (BinaryVector l × Q) + card (BinaryVector l × Q)) +
      (129 * l * card (BinaryVector l × Q) + card K))) fun z : BinaryVector T → Fin l ⊕ BinaryVector l × Q ⊕ K → F =>
      indicator2 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := representable_shift_check (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) (K := BinaryVector l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => dependsOnOneCoord_proj _) (fun _ => dependsOnOneCoord_proj _) (fun _ => dependsOnOneCoord_proj _)
  have h2 := representable_shift_check (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => dependsOnOneCoord_proj _) (fun _ => dependsOnOneCoord_proj _) (fun _ => dependsOnOneCoord_proj _)
  refine translated_mono_congr (translated_sum_aux (B := BinaryVector l × Q) (translated_product_of_local (T := T) (indicator_and h1 h2))) le_rfl fun z => ?_
  simp only [← indicator_forall_eq_prod]
  symm
  refine Carry2.sum_indicator_eq_mul (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem translated_transpose_bound {T' l T : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Q : Type) [Fintype Q] (S : BinaryVector l → Prop) :
    hasSizeWithAdvice (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryVector T → BinaryVector l × Q ⊕ Q × {j // S j} → F =>
      indicator2 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : BinaryVector l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : BinaryVector l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := translated_shift_check (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, translated_mono_congr h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (BinaryVector l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show indicator2 _ = indicator2 _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end AuxiliaryTheory.SignedSumProduct
