/- Reading edition
Sums counts by successive coordinate flips on a binary cube and uses the resulting
recurrence to bound the cost of testing total Hamming weight.
-/

module

public import P.Auxiliary.B.BinarySumAndPrefixConstraints

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
namespace Size2
variable {T : ℕ}

def scaleParameter (T i : ℕ) : BinaryVector T := fun j => if j.1 = i then 1 else 0

lemma unit_vector_add_self (i : ℕ) : scaleParameter T i + scaleParameter T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def cubePartialSum (c : BinaryVector T → ℕ) : ℕ → BinaryVector T → ℕ
  | 0, g => c g
  | i + 1, g => cubePartialSum c i g + cubePartialSum c i (g + scaleParameter T i)

variable {c : BinaryVector T → ℕ} {m : ℕ}

lemma cube_partial_sum_le (h : ∀ g, c g ≤ m) : ∀ i g, cubePartialSum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [cubePartialSum] using h g
  | i + 1, g => by
    have h1 := cube_partial_sum_le h i g
    have h2 := cube_partial_sum_le h i (g + scaleParameter T i)
    rw [cubePartialSum, pow_succ, mul_right_comm]; omega

lemma sum_cube_partial_sum : ∀ i, ∑ g, cubePartialSum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [cubePartialSum]
  | i + 1 => by
    have : ∑ g, cubePartialSum c i (g + scaleParameter T i) = ∑ g, cubePartialSum c i g :=
      Equiv.sum_comp (Equiv.addRight (scaleParameter T i)) (cubePartialSum c i)
    simp only [cubePartialSum, sum_add_distrib, this, sum_cube_partial_sum i]; ring

lemma cube_partial_sum_flip_invariant : ∀ i j, j < i → ∀ g, cubePartialSum c i (g + scaleParameter T j) = cubePartialSum c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [cubePartialSum, cubePartialSum, add_assoc, unit_vector_add_self, add_zero, add_comm]
    · rw [cubePartialSum, cubePartialSum, add_right_comm, cube_partial_sum_flip_invariant i j l, cube_partial_sum_flip_invariant i j l]

lemma eq_zero_value_of_flip_invariant (h : ∀ j < T, ∀ g, c (g + scaleParameter T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : BinaryVector T) = scaleParameter T a := funext fun j => by simp [scaleParameter, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma cube_partial_sum_eq_total (g) : cubePartialSum c T g = ∑ g, c g := by
  have k := eq_zero_value_of_flip_invariant (cube_partial_sum_flip_invariant (c := c) T)
  have := sum_cube_partial_sum (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma cube_partial_sum_iff_recurrence (r : BinaryVector T → Fin (T + 1) → ℕ) : (∀ g i, r g i = cubePartialSum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + scaleParameter T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma weight_test_cost_of_threshold_lt {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hIndexJ : card J ≤ 2 ^ T) : hasTranslationInvariantSize (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, DependsOnOneCoord fun x : BinaryVector T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => DependsOnOneCoord.coord3 _
  have : Nonempty (BinaryVector T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine translated_mono_congr (translated_sum_aux (translated_product_of_local (indicator_and (indicator_and (count2 (fun j => (ha j).reindex2 fun i => (0, .inl i)) (v 0 0))
    (indicator_forall fun i : Fin T => binary_add_circuit _ (v 0 i.castSucc) (v (scaleParameter T i) i.castSucc) (v 0 i.succ) (DependsOnOneCoord.const 0)))
    (Carry2.binary_lt_with_carry _ (v 0 (.last T)) (fun k => DependsOnOneCoord.const (binaryDecode (2 * T + 1) σ k)) (DependsOnOneCoord.const 1) (DependsOnOneCoord.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, cubePartialSum (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := cube_partial_sum_le (fun g => (weaken_factorial_parameter _).trans hIndexJ) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_boolIndicator, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, binaryEncode_binaryDecode hσ,
    ← le_iff_lt_or_eq]
  refine (Carry2.sum_indicator_eq_mul (fun g p => binaryDecode _ (cubePartialSum (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← cube_partial_sum_iff_recurrence (c := fun g => wt (a (x g))) fun g i => binaryEncode fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (eq_binaryDecode_of_encode_eq (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact binaryEncode_binaryDecode (hlt i g)
  · rintro rfl
    simp only [binaryEncode_binaryDecode (hlt _ _)]
    simp only [Fin.val_last, cube_partial_sum_eq_total, forall_const]

lemma weight_test_cost_bound {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (σ : ℕ) (hIndexJ : card J ≤ 2 ^ T) :
    hasTranslationInvariantSize (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F => indicator2 (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact weight_test_cost_of_threshold_lt ha h hIndexJ
  refine translated_mono_congr (local_rules.loc representable_one) le_rfl fun x => ?_
  rw [prod_const_one, bool_indicator_of_true]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (weaken_factorial_parameter _).trans hIndexJ
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end Size2
end
end AuxiliaryTheory.SignedSumProduct
