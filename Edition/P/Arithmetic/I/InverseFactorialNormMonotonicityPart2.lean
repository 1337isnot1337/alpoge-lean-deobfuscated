/- Reading edition
Proves monotonicity of the maximum of one and the inverse factorial absolute value by
distinguishing whether all natural numbers have absolute value at most one.
-/

module
public import P.Arithmetic.P.PowerSeriesRootBoundAssemblyPart2
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

namespace MaxOneInvAbsFactorialMonotone

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem abv_factorial_pos (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem abv_factorial_antitone_of_bounded (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmLeD : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmLeD
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem one_le_abv_nat_cast_of_not_bounded (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem one_le_abv_factorial_of_not_bounded (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_abv_nat_cast_of_not_bounded w h k.succ_pos) ih

end MaxOneInvAbsFactorialMonotone

open MaxOneInvAbsFactorialMonotone in
theorem max_one_inv_abs_factorial_mono : MaxOneInvAbsFactorialMonotone := by
  intro L _ _ w m d hmLeD
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (abv_factorial_pos w d) (abv_factorial_antitone_of_bounded w h hmLeD))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_abv_factorial_of_not_bounded w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (one_le_abv_factorial_of_not_bounded w h d))]

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
