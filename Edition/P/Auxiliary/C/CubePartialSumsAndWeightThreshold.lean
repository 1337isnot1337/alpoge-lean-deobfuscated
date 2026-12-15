/- Reading edition
Defines iterated partial sums over the Boolean cube 𝔽2ᵀ, proves total sum and
flip-invariance identities, and uses them to build translation-invariant circuits testing
whether a summed weight stays below a threshold.
-/

module
public import P.Auxiliary.B.BinarySumAndPrefixConstraintsPart2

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

lemma unit_vector_add_self (i : ℕ) : scaleParameter T i + scaleParameter T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def cubePartialSum (c : BinaryVector T → ℕ) : ℕ → BinaryVector T → ℕ
  | 0, g => c g
  | i + 1, g => cubePartialSum c i g + cubePartialSum c i (g + scaleParameter T i)

variable {c : BinaryVector T → ℕ} {m : ℕ}

lemma cube_partial_sum_le_pow_mul (h : ∀ g, c g ≤ m) : ∀ i g, cubePartialSum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [cubePartialSum] using h g
  | i + 1, g => by
    rw [cubePartialSum, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (cube_partial_sum_le_pow_mul h i g) (cube_partial_sum_le_pow_mul h i _)

lemma sum_cube_partial_sum : ∀ i, ∑ g, cubePartialSum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [cubePartialSum]
  | i + 1 => by
    simp only [cubePartialSum, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (scaleParameter T i)) (fun x => cubePartialSum c i (x + scaleParameter T i)) (cubePartialSum c i)
      fun _ => rfl, sum_cube_partial_sum i]
    ring

lemma cube_partial_sum_add_scale_parameter : ∀ i j, j < i → ∀ g, cubePartialSum c i (g + scaleParameter T j) = cubePartialSum c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [cubePartialSum, cubePartialSum, add_assoc, unit_vector_add_self, add_zero, add_comm]
    · rw [cubePartialSum, cubePartialSum, cube_partial_sum_add_scale_parameter i j h, add_right_comm, cube_partial_sum_add_scale_parameter i j h]

lemma eq_zero_value_of_flip_invariant (h : ∀ j < T, ∀ g, c (g + scaleParameter T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = scaleParameter T i := by
    funext j
    simp [scaleParameter, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @eq_zero_value_of_unit_invariant Val.empty2 T (fun g => indicator2 (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [indicator2] using this

lemma cube_partial_sum_eq_total (g) : cubePartialSum c T g = ∑ g, c g := by
  have hc := eq_zero_value_of_flip_invariant (c := cubePartialSum c T) (fun j hj g => cube_partial_sum_add_scale_parameter T j hj g)
  have := sum_cube_partial_sum (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [BinaryVector] using this

lemma cube_partial_sum_iff_recurrence (r : BinaryVector T → Fin (T + 1) → ℕ) : (∀ g i, r g i = cubePartialSum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + scaleParameter T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, cubePartialSum], fun i => by simp [h, cubePartialSum]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [cubePartialSum] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [cubePartialSum]

variable [Val] {ι J : Type} [Fintype J]

lemma weight_test_cost_of_threshold_lt {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hIndexJ : card J ≤ 2 ^ T) : hasTranslationInvariantSize (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : BinaryVector T × (ι ⊕ B) → F) (h : BinaryVector T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (BinaryVector T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, DependsOnOneCoord fun y : BinaryVector T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : DependsOnOneCoord fun _ : BinaryVector T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : DependsOnOneCoord fun y : BinaryVector T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := count2 (a := fun y : BinaryVector T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := indicator_forall (p := fun (i : Fin T) (y : BinaryVector T × (ι ⊕ B) → F) =>
      binaryEncode (R y 0 i.succ) = binaryEncode (R y 0 i.castSucc) + binaryEncode (R y (scaleParameter T i) i.castSucc) + (0 : F).val)
    fun i => binary_add_circuit w (hR 0 i.castSucc) (hR (scaleParameter T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := Carry2.binary_lt_with_carry w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => binaryDecode w σ)
    (hR 0 (Fin.last T)) (fun i => hK (binaryDecode w σ i)) (hK 1) (hK 1)
  have hS := translated_sum_aux (B := B) (translated_product_of_local (T := T) (indicator_and h1 (indicator_and h2 h3)))
  refine translated_mono_congr hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [prod_boolIndicator, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      binaryEncode_binaryDecode hσ]
    set c : BinaryVector T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : cubePartialSum c i g < 2 ^ w := by
      refine (cube_partial_sum_le_pow_mul (m := card J) (fun g => weaken_factorial_parameter _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) hIndexJ
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine Carry2.sum_indicator_eq_mul (fun g (p : B) => binaryDecode w (cubePartialSum c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (cube_partial_sum_iff_recurrence (c := c) fun g i => binaryEncode fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (eq_binaryDecode_of_encode_eq (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, cube_partial_sum_eq_total] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : binaryEncode (binaryDecode w (cubePartialSum c i g)) = cubePartialSum c i g := binaryEncode_binaryDecode (hf i g)
      have e := (cube_partial_sum_iff_recurrence _).1 hr g
      have hl : binaryEncode (binaryDecode w (cubePartialSum c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, cube_partial_sum_eq_total]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma weight_test_cost_bound {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (σ : ℕ) (hIndexJ : card J ≤ 2 ^ T) :
    hasTranslationInvariantSize (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F => indicator2 (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact weight_test_cost_of_threshold_lt ha hσ hIndexJ
  refine translated_mono_congr (translated_product_of_local (T := T) (representable_one (ι := BinaryVector T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, bool_indicator_of_true]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : BinaryVector T, card J := sum_le_sum fun g _ => weaken_factorial_parameter _
    _ = 2 ^ T * card J := by simp [BinaryVector]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ hIndexJ
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end Size2
end
end AuxiliaryTheory.SignedSumProduct
