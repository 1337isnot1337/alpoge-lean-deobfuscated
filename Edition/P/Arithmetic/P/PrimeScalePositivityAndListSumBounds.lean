/- Reading edition
Derives positivity of a nonnegative scale from a prime upper bound and bounds sums of
uniformly bounded nonnegative list entries by length estimates.
-/

import P.Arithmetic.P.PrimeUpperBoundScalePositivity

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory

theorem scale_pos_of_prime_le : scalePosOfPrimeUpperBound := by
  intro q J hq hIndexJ hle
  by_contra hNonzero
  have h0 : J = 0 := le_antisymm (not_lt.mp hNonzero) hIndexJ
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem list_sum_bounds_of_length_le : listSumBoundsOfLengthLe := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end ArithmeticCore.E.LiftedConstraints
