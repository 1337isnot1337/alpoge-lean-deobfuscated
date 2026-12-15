/- Reading edition
Defines computable functions bounded by an Ackermann level depending on the tower index,
and proves closure under addition, multiplication, powers and factorials, plus a uniform
level-five Ackermann bound.
-/

import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

variable {α : Type} [Primcodable α] {s f f' : α → ℕ} {i j c : ℕ}

structure TowerConstants2 (s : α → ℕ) (i : ℕ) (f : α → ℕ) : Prop where
  computable3 : Computable f
  le : ∀ a, f a ≤ ack 4 (s a + 2 * i + 1)

namespace TowerConstants2

theorem mono (h : TowerConstants2 s i f) (o : i ≤ j) : TowerConstants2 s j f :=
  ⟨h.1, fun a => (h.2 a).trans (ack_mono_right 4 (by omega))⟩

theorem towerConstants_zero2 (h : Computable f) (o : ∀ a, f a ≤ s a) : TowerConstants2 s 0 f :=
  ⟨h, fun a => (o a).trans ((Nat.le_succ _).trans (lt_ack_right _ _).le)⟩

theorem const (o : c ≤ 99) : TowerConstants2 s i fun _ => c := ⟨.const c, fun a => by
  refine le_trans ?_ (ack_mono_right 4 (Nat.le_add_left 1 _))
  rw [ack_succ_succ, ack_succ_zero, ack_three, ack_three]
  omega⟩

private theorem towerConstants_of_pair (h : TowerConstants2 s i f) (h' : TowerConstants2 s i f') {u : α → ℕ} (hu : Computable u)
    (o : ∀ a t, f a ≤ t → f' a ≤ t → u a ≤ (t + 2) ^ (t + 2)) : TowerConstants2 s (i + 1) u := ⟨hu, fun a => by
  refine (o a _ (h.2 a) (h'.2 a)).trans ?_
  rw [show s a + 2 * (i + 1) + 1 = s a + 2 * i + 1 + 1 + 1 by omega, ack_succ_succ 3 (_ + 1 + 1), ack_succ_succ 3 (_ + 1)]
  generalize ack 4 _ = t
  have e : (t + 2) ^ 2 ≤ ack 3 t := by simpa only [ack_zero] using ack_add_one_sq_lt_ack_add_three 0 t
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
  rw [← pow_mul, ← sq]
  refine (Nat.pow_le_pow_right two_pos e).trans ?_
  have := Nat.two_pow_pos (ack 3 t)
  rw [ack_three (ack 3 t), pow_add]
  omega⟩

private theorem add_two_sq_le_pow_self (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right t.succ.succ_pos le_add_self

theorem add (h : TowerConstants2 s i f) (h' : TowerConstants2 s i f') : TowerConstants2 s (i + 1) fun a => f a + f' a :=
  towerConstants_of_pair h h' (Computable2.tailComplementSum.add h.1 h'.1) fun _ t _ _ => (add_two_sq_le_pow_self t).trans' (by nlinarith)

theorem mul (h : TowerConstants2 s i f) (h' : TowerConstants2 s i f') : TowerConstants2 s (i + 1) fun a => f a * f' a :=
  towerConstants_of_pair h h' (Computable2.tailComplementSum.mul h.1 h'.1) fun _ t _ _ => (add_two_sq_le_pow_self t).trans' (by rw [sq]; gcongr <;> omega)

theorem pow (h : TowerConstants2 s i f) (h' : TowerConstants2 s i f') : TowerConstants2 s (i + 1) fun a => f a ^ f' a :=
  towerConstants_of_pair h h' (Computable2.tailComplementSum.pow h.1 h'.1) fun _ _ _ _ => by gcongr <;> omega

theorem factorial2 (h : TowerConstants2 s i f) : TowerConstants2 s (i + 1) fun a => (f a).factorial :=
  ⟨Computable2.tailComplementSum.factorial2 h.1, fun a => (f a).factorial_le_pow.trans ((h.pow h).2 a)⟩

theorem le_ack_of_towerConstants (h : TowerConstants2 s i f) (o : i ≤ 250) (a : α) : f a ≤ ack 5 (s a + 5) := by
  rw [ack_succ_succ]
  refine (h.2 a).trans (ack_mono_right 4 (le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans
    (ack_succ_right_le_ack_succ_left 4 _))))
  have := (s a).lt_two_pow_self
  rw [ack_three, show s a + 4 + 1 + 1 + 3 = s a + 9 from rfl, pow_add]
  omega

end TowerConstants2

end PeriodLatticeRealization
