/- Reading edition
Shows that positive iterates and jumps preserve growth functions and derives arithmetic
bounds and comparisons between iterates, jumps and lifts.
-/

import P.Vojta.E.EffectivePolynomialSizePredicates

section

namespace ArithmeticCore.V.Vojta
variable {G G' : ℕ → ℕ}

namespace Good

theorem add_two_le_growth (h : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lowerTail (h : Good G) (b : ℕ) : b < G b := by have := h.add_two_le_growth b; omega

theorem add_le_iterate (h : Good G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lowerTail (G^[i] b); omega

theorem le_growth_iterate (h : Good G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.add_le_iterate i b)

theorem growth_iterate_upper_bound (h : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_growth_iterate k b'))

theorem up (h : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.growth_iterate_upper_bound hij le_rfl)

theorem mul_le_next_iterate2 (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem twice_pow_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.mul_le_next_iterate2 (by omega) (by omega)

theorem val_add_le (h : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.mul_le_next_iterate2 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le_growth (h : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.twice_pow_le hx hx)

theorem thousand_le_iterate (h : Good G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.mul_le_next_iterate2 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.mul_le_next_iterate2 (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))

theorem iterate (h : Good G) {i : ℕ} (hi : 0 < i) : Good G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.growth_iterate_upper_bound (i := 1) hi le_rfl)⟩

theorem iterate_le_jump (h : Good G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump2 G b :=
  h.growth_iterate_upper_bound hn le_rfl

theorem iterate_le_of_le_ninety_nine (h : Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump2 G b :=
  h.iterate_le_jump (h.up (h.twice_pow_le (le_trans (by norm_num) (h.thousand_le_iterate b))
    (le_trans (by omega) (h.thousand_le_iterate b))) (by norm_num))

theorem le_jump (h : Good G) (b : ℕ) : G b ≤ jump2 G b := h.iterate_le_of_le_ninety_nine (i := 0) (by norm_num) b

theorem jump2 (h : Good G) : Good (jump2 G) :=
  ⟨fun _ _ hb => h.growth_iterate_upper_bound (h.growth_iterate_upper_bound le_rfl hb) hb, fun b => (h.2 b).trans (h.le_jump b)⟩

theorem jump_iterate_step_bounded (h : Good G) (i : ℕ) : Good (Vojta.jump2^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump2

theorem jump_iterate_mono (h : Good G) (i j b : ℕ) : Vojta.jump2^[i] G b ≤ Vojta.jump2^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.jump_iterate_step_bounded _).le_jump b)

theorem projective_bound_le_discr_factor (h : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.growth_iterate_upper_bound (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end Good

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem IteratedLift.lift {i : ℕ} (h : IteratedLift (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b).trans
    ((h.1.jump_iterate_mono 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end ArithmeticCore.V.Vojta
