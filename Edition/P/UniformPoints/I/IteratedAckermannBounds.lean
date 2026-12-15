/- Reading edition
Defines iterated Ackermann bounds and proves monotonicity, composition, arithmetic closure
estimates, and a bound for sequences satisfying an iterative growth inequality.
-/

import Mathlib

set_option autoImplicit false
namespace UniformPoints2.W
def ackIterate (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem ack_iterate_eq : ackIterate k j x = (ack k)^[j] x := rfl
theorem ack_iterate_succ : ackIterate k (j + 1) x = ack k (ackIterate k j x) := Function.iterate_succ_apply' _ j x
theorem ack_iterate_add : ackIterate k j (ackIterate k j' x) = ackIterate k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem le_ack_iterate : x ≤ ackIterate k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem ack_iterate_mono (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : ackIterate k j x ≤ ackIterate k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem ack_iterate_le_ack_succ : ackIterate k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [ack_iterate_succ, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem twice_last_radius_le_twice_total : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem hundred_le_lam (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : ackIterate 3 3 x ≤ ack k x := ack_iterate_le_ack_succ.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans twice_last_radius_le_twice_total))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (twice_last_radius_le_twice_total.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans twice_last_radius_le_twice_total
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans twice_last_radius_le_twice_total)
attribute [irreducible] ackIterate
abbrev E := ackIterate 7
abbrev Control (k j x a : ℕ) : Prop := a ≤ ackIterate k j x
namespace Control
theorem pairSub (h : a ≤ x := by omega) : Control k j x a := h.trans le_ack_iterate
theorem mono (h : Control k j x a) (e : j ≤ j' := by norm_num) : Control k j' x a := h.trans (ack_iterate_mono le_rfl e le_rfl)
theorem map_mem2 (h : C ≤ ackIterate k' j' a) (ha : Control k j x a) (e : k' ≤ k := by omega) : Control k (j' + j) x C := (h.trans (ack_iterate_mono e le_rfl ha)).trans_eq ack_iterate_add
theorem discriminant_estimates_le_bound (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : Control k (j + 1) x a := (h.trans (hundred_le_lam e).2).trans_eq ack_iterate_succ.symm
theorem pow (ha : Control k j x a) (hb : Control k j x b) (e : 6 ≤ k := by omega) : Control k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (hundred_le_lam e).1)).trans_eq ack_iterate_succ.symm
theorem exists_lattice_matrix_factorization (h : a ≤ (ackIterate k j x + 2) * (ackIterate k j x + 2)) (e : 6 ≤ k) : Control k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hundred_le_lam e).1))).trans_eq ack_iterate_succ.symm
theorem mul (ha : Control k j x a) (hb : Control k j x b) (e : 6 ≤ k := by omega) : Control k (j + 1) x (a * b) := exists_lattice_matrix_factorization (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : Control k j x a) (hb : Control k j x b) (e : 6 ≤ k := by omega) : Control k (j + 1) x (a + b) := exists_lattice_matrix_factorization (by nlinarith) e
theorem succ_of_scale_by_q (ha : Control k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : Control k (j + 1) x (a + b) := exists_lattice_matrix_factorization (by nlinarith) e
theorem branchSelector (ha : Control k j x a) (e : 6 ≤ k := by omega) : Control k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : Control k j x a) (hb : Control k j x b) : Control k j x (max a b) := max_le ha hb
theorem ultrafilterProd (h : C ≤ ackIterate k b a) (ha : Control (k + 1) j x a) (hb : Control (k + 1) j x b) (e : 5 ≤ k := by omega) : Control (k + 1) (j + 2) x C :=
  (h.trans (ack_iterate_le_ack_succ.trans (ack_mono_right _ (add hb ha)))).trans_eq ack_iterate_succ.symm
theorem of_recurrence (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ ackIterate k j (f i)) (i : ℕ) : Control k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact le_ack_iterate
  | succ i ih => exact (map_mem2 (h i) ih).mono (le_of_eq (by ring))
end Control
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := Control.mono (j := 3) (.pow (.succ_of_scale_by_q .pairSub) (.pow (.succ_of_scale_by_q .pairSub) .discriminant_estimates_le_bound))
end UniformPoints2.W
