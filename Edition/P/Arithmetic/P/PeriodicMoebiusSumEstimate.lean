/- Reading edition
Sums individual periodic counting errors with Möbius weights and uses their absolute
values to restrict the resulting error bound to squarefree indices.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace MoebiusCountErrorBound

theorem abs_moebius_count_sub_le (hP : PeriodicDivisibilityCountBound) (f : ℤ[X]) (k X d : ℕ) (hd : 1 ≤ d) :
    |(ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k)| ≤
      |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod2 f (d ^ k) := by
  have h := hP f (d ^ k) X (Nat.one_le_pow _ _ hd)
  push_cast at h
  have e : (ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k) =
      (ArithmeticFunction.moebius d : ℝ) * ((divisibleValueCount f (d ^ k) X : ℝ) - X * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k) := by
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem abs_moebius_eq_squarefree_indicator (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end MoebiusCountErrorBound

open MoebiusCountErrorBound in
theorem periodic_rectangle_sum (hP : PeriodicDivisibilityCountBound) : MoebiusCountErrorBound := by
  intro f k Y X _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X -
          X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k)|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod2 f (d ^ k) :=
        Finset.sum_le_sum fun d hd => abs_moebius_count_sub_le hP f k X d (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod2 f (d ^ k) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [abs_moebius_eq_squarefree_indicator]
        split_ifs <;> simp

end ArithmeticCore.PolynomialValues2
