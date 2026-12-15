/- Reading edition
Builds bounded auxiliary tests for equality and sums of binary encodings, expresses
Hamming weight as a sum, and verifies initial segments determined by binary inputs.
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
variable [V : Val]
namespace Size2

lemma auxiliary_binary_encode_eq {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, DependsOnOneCoord (a · i)) (hb : ∀ i, DependsOnOneCoord (b · i)) : hasSizeBound (m + n) fun x => indicator2 (binaryEncode (a x) = binaryEncode (b x)) := by
  refine (circuit_indicator_eq (dependsOnOneCoord_padTo (w := m + n) ha) (dependsOnOneCoord_padTo (w := m + n) hb)).mono (by simp) fun x => bool_indicator_congr ?_
  rw [← binaryEncode_injective.eq_iff, binaryEncode_padTo (Nat.le_add_right m n), binaryEncode_padTo (Nat.le_add_left n m)]

omit V in
lemma sum_binary_encode_lt_pow {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, binaryEncode (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, binaryEncode (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (binaryEncode_lt_two_pow _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma exists_two_part_sum_split {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma exists_auxiliary_binary_sum_bound {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, DependsOnOneCoord (a · j i)) → (∀ i, DependsOnOneCoord (o · i)) →
      hasSizeBound s fun x => indicator2 (binaryEncode (o x) = ∑ j ∈ S, binaryEncode (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (auxiliary_binary_encode_eq (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binaryEncode_eq_sum]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (auxiliary_binary_encode_eq ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := exists_two_part_sum_split (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (circuit_substitute_encoded (w := v + n) (v := fun x b => ∑ j ∈ H b, binaryEncode (a x j))
      (p := fun x c => binaryEncode (o x) = c true + c false) (fun x b => sum_binary_encode_lt_pow (hH b) _)
      (indicator_forall fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).reindex2 Sum.inl) fun i => DependsOnOneCoord.coord3 _)
      (congr_fun2 (binary_add_circuit (v + (n + 1)) (a := fun x => tensorPow_regroup _ fun i => x (.inr (true, i)))
        (b := fun x => tensorPow_regroup _ fun i => x (.inr (false, i))) (dependsOnOneCoord_padTo fun _ => DependsOnOneCoord.coord3 _) (dependsOnOneCoord_padTo fun _ => DependsOnOneCoord.coord3 _)
        (fun i => (ho i).reindex2 Sum.inl) (DependsOnOneCoord.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [binaryEncode_padTo hw, ZMod.val_zero, add_zero]

omit V in
lemma exists_pow_two_between (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma auxiliary_binary_sum {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnOneCoord (a · j i))
    (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (45 * (card J * (v + 1)) + w) fun x => indicator2 (binaryEncode (o x) = ∑ j, binaryEncode (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (auxiliary_binary_encode_eq (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binaryEncode_eq_sum]
  obtain ⟨n, h1, h2⟩ := exists_pow_two_between (card J)
  obtain ⟨s, hs, ht⟩ := exists_auxiliary_binary_sum_bound (J := J) (v := v) n
  refine (circuit_substitute_encoded (G := Unit) (w := v + n) (v := fun x _ => ∑ j, binaryEncode (a x j))
    (p := fun x c => binaryEncode (o x) = c ()) (fun x _ => sum_binary_encode_lt_pow h1 _)
    (indicator_forall fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).reindex2 Sum.inl) fun i => DependsOnOneCoord.coord3 _)
    (auxiliary_binary_encode_eq (fun i => (ho i).reindex2 Sum.inl) fun i => DependsOnOneCoord.coord3 (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma weight_eq_sum_single_bit_encodings (a : J → F) : wt a = ∑ j, binaryEncode fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases zmod2_eq_zero_or_one (a j) with e | e <;> simp [e, binaryEncode_eq_sum, ZMod.val_one]

omit V [Nonempty ι] in
lemma weaken_factorial_parameter (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count2 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, DependsOnOneCoord (a · j))
    (ho : ∀ i, DependsOnOneCoord (o · i)) : hasSizeBound (90 * card J + w) fun x => indicator2 (binaryEncode (o x) = wt (a x)) :=
  (auxiliary_binary_sum (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [weight_eq_sum_single_bit_encodings]

def clampedPred {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma prefix_indicator_iff {n N : ℕ} (o : Fin n → F) : (∀ j, o j = indicator2 (j.1 < N)) ↔
    (∀ j, o j = 1 → o (clampedPred j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [eq_indicator_iff_one_iff]
  have key : (∀ j, o j = 1 → o (clampedPred j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (weaken_factorial_parameter o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (clampedPred j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma auxiliary_binary_prefix {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (ho : ∀ i, DependsOnOneCoord (o · i)) : hasSizeBound (200 * (n + w + 1)) fun x => indicator2 (∀ j, o x j = indicator2 (j.1 < binaryEncode (a x))) := by
  have c : ∀ t, DependsOnOneCoord fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have ho' := fun j => (ho j).reindex2 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := dependsOnOneCoord_padTo (w := n + w) fun j => (ha j).reindex2 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (count2 ho' fun i => c (some i))
    (Carry2.binary_lt_with_carry (n + w) (fun i => c (some i)) ha' (DependsOnOneCoord.const 0) (c none)))
    (indicator_and (indicator_forall fun j => atom_relation (ho' j) (ho' (clampedPred j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (indicator_and (Carry2.binary_lt_with_carry (n + w) (fun i => c (some i)) ha' (DependsOnOneCoord.const 1) (DependsOnOneCoord.const 1))
      (indicator_forall fun j => atom_relation (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (indicator2 (wt (o x) < binaryEncode (a x))) (binaryDecode (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((weaken_factorial_parameter _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, binaryEncode_padTo (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, prefix_indicator_iff]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [eq_indicator_iff_one_iff.2 (h.1 ▸ h.2), congrFun (eq_binaryDecode_of_encode_eq h.1) i]
  · rintro rfl
    simp only [Option.elim, binaryEncode_binaryDecode hlt, indicator_eq_one_iff, and_self]
  · rintro rfl
    simp only [Option.elim, binaryEncode_binaryDecode hlt, indicator_eq_one_iff, imp_forall_iff]

end Size2
end
end AuxiliaryTheory.SignedSumProduct
