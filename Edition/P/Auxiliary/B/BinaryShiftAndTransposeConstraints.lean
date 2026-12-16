/- Reading edition
Proves size bounds for shifted lookup equalities by induction over shift bits and lifts
to translated_shift_check. Using BinaryVector l advice from ε and mod-2 cancellation,
proves a 1000 * (l + 1) * 2 ^ l * card Q hasSizeWithAdvice transpose bound.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks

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

lemma partialShift_univ {l : ℕ} (s : BinaryVector l) : partialShift univ s = s := univ_sum_single s

lemma representable_partial_shift_check {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BinaryVector l} {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F},
      (∀ i, DependsOnOneCoord (s · i)) → (∀ p, DependsOnOneCoord (u · p)) → (∀ k, DependsOnOneCoord (v · k)) →
      hasSizeBound (129 * #L * card (BinaryVector l × Q) + card K) fun x =>
        indicator2 (∀ k, v x k = u x ((r k).1 + partialShift L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu hv
    refine (indicator_forall fun k => atom_relation (hv k) (hu (r k)) (hv k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [partialShift]
  | insert i L hi ih =>
    intro ι s u v hs hu hv
    have hIndicatorBound : hasSizeBound (card (BinaryVector l × Q) * 128) fun x : ι ⊕ BinaryVector l × Q → F => indicator2 (∀ p : BinaryVector l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine hasSizeBound_of_pointwise_eq (indicator_forall fun p : BinaryVector l × Q => circuit_four_input_pred (.coord3 (.inr p)) ((hs i).reindex2 .inl) ((hu p).reindex2 .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).reindex2 .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases zmod2_eq_zero_or_one (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have hInductionBound := ih (ι := ι ⊕ BinaryVector l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).reindex2 .inl) (fun _ => .coord3 _)
      fun k => (hv k).reindex2 .inl
    refine of_size_le (elim_unique_witness (indicator_and hIndicatorBound hInductionBound) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, partialShift, sum_insert hi, add_comm (Pi.single i (s x i) : BinaryVector l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma representable_shift_check {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) {s : (ι → F) → BinaryVector l}
    {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, DependsOnOneCoord (s · i)) (hu : ∀ p, DependsOnOneCoord (u · p))
    (hv : ∀ k, DependsOnOneCoord (v · k)) :
    hasSizeBound (129 * l * card (BinaryVector l × Q) + card K) fun x => indicator2 (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [partialShift_univ, card_univ, Fintype.card_fin] using representable_partial_shift_check r univ hs hu hv

lemma translated_shift_check {l T : ℕ} (τ : BinaryVector l → BinaryVector T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) :
    hasTranslationInvariantSize (card (BinaryVector l × Q) + ((129 * l * card (BinaryVector l × Q) + card (BinaryVector l × Q)) +
      (129 * l * card (BinaryVector l × Q) + card K))) fun z : BinaryVector T → Fin l ⊕ BinaryVector l × Q ⊕ K → F =>
      indicator2 (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have hEvalId := representable_shift_check (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .coord3 _) (fun _ => .coord3 _) fun _ => .coord3 _
  have hEvalR := representable_shift_check (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .coord3 _) (fun _ => .coord3 _) fun _ => .coord3 _
  refine translated_mono_congr (translated_sum_aux (translated_product_of_local (indicator_and hEvalId hEvalR))) le_rfl fun z => ?_
  simp only [prod_boolIndicator, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (SignedSumProduct.Carry2.sum_indicator_of_unique (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem translated_transpose_bound {T' l T : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Q : Type) [Fintype Q] (S : BinaryVector l → Prop) :
    hasSizeWithAdvice (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryVector T → BinaryVector l × Q ⊕ Q × {j // S j} → F =>
      indicator2 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (BinaryVector l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    translated_mono_congr (translated_shift_check (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => bool_indicator_congr ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (BinaryVector l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (BinaryVector l × Q))]
  have two : ∀ a b : BinaryVector l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have hAddCancelBoth : ∀ a b : BinaryVector l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, hAddCancelBoth, Subtype.forall]

end
end AuxiliaryTheory.SignedSumProduct
