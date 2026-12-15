/- Reading edition
Proves the recursive numeric bound is monotone in both arguments and grows at most like
(8M+8)^(3^l), by induction using a cubic step estimate.
-/

import P.Arithmetic.W.WittGridExtensionAndRecursiveBoundsPart2

namespace ArithmeticCore.ConstantTuple2

theorem recursiveBound_zero (M : ℕ) : recursiveBound 0 M = 0 := rfl

theorem recursiveBound_succ (l M : ℕ) : recursiveBound (l + 1) M = 2 * M + recursiveBound l (8 * (2 * M + 1) ^ 2) := rfl

theorem recursiveBound_mono_right : ∀ (l M M' : ℕ), M ≤ M' → recursiveBound l M ≤ recursiveBound l M'
  | 0, M, M', _ => by simp [recursiveBound_zero]
  | l + 1, M, M', h => by
    rw [recursiveBound_succ, recursiveBound_succ]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := recursiveBound_mono_right l _ _ h1
    omega

theorem recursiveBound_le_succ (l M : ℕ) : recursiveBound l M ≤ recursiveBound (l + 1) M := by
  rw [recursiveBound_succ]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := recursiveBound_mono_right l _ _ h1
  omega

theorem recursiveBound_mono_left (M l l' : ℕ) (h : l ≤ l') : recursiveBound l M ≤ recursiveBound l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (recursiveBound_le_succ _ M)

theorem pow_add_le_add_pow (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_le_add_pow a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem recursive_step_le_cube (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem recursiveBound_le_tower : ∀ (l M : ℕ), recursiveBound l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [recursiveBound_zero]
  | l + 1, M => by
    rw [recursiveBound_succ]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := recursiveBound_le_tower l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      pow_add_le_add_pow _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact recursive_step_le_cube M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem recursive_bound_statement_holds : recursive_bound_spec := by
  refine ⟨fun l l' M M' hl hM => ?_, recursiveBound_le_tower⟩
  exact le_trans (recursiveBound_mono_right l M M' hM) (recursiveBound_mono_left M' l l' hl)

end ArithmeticCore.ConstantTuple2
