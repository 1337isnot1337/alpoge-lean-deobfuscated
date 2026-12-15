/- Reading edition
Proves that the maximum of one and the reciprocal factorial absolute value increases
weakly with the index by distinguishing whether all natural numbers have absolute value at
most one.
-/

import P.ExplicitBounds.P.PowerSeriesRootBoundFramework
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Algebra.Ring.Basic

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials

namespace FactorialNormMonotone

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem factorial_abv_pos (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem factorial_abv_antitone_of_nat_le_one (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmLeD : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmLeD
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem one_le_nat_abv_of_not_all_le_one (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem one_le_factorial_abv_of_not_all_le_one (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_nat_abv_of_not_all_le_one w h k.succ_pos) ih

end FactorialNormMonotone

open FactorialNormMonotone in
theorem max_one_inv_factorial_abv_mono : FactorialNormMonotone := by
  intro L _ _ w m d hmLeD
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (factorial_abv_pos w d) (factorial_abv_antitone_of_nat_le_one w h hmLeD))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_factorial_abv_of_not_all_le_one w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (one_le_factorial_abv_of_not_all_le_one w h d))]

end ArithBounds.ProjectiveEstimates.LevelPolynomials
