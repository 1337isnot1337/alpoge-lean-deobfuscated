import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Why anticommuting with an invertible matrix forces trace zero

We split the proof of `Matrix.w853103` into three steps. Cancelling `B` against
its inverse gives one way to compute the trace of `M * B * B⁻¹`. Swapping `M`
and `B` introduces a minus sign and leaves a conjugate of `M` inside the trace.
Only the final cancellation of `2` needs the characteristic assumption.
-/

namespace AnticommutingTrace

section

variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F] {B : Matrix n n F}

-- Project 04 · P.M35388 · lines 11–13 · adapted
/-- The nonzero determinant lets us cancel the two rightmost factors. -/
theorem trace_mul_mul_inv (M : Matrix n n F) (hB : B.det ≠ 0) :
    (M * B * B⁻¹).trace = M.trace := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

-- Project 04 · P.M35388 · lines 14–16 · adapted
/-- Cyclicity moves the leading factor to the end, where it cancels with its inverse. -/
theorem trace_conj (M : Matrix n n F) (hB : B.det ≠ 0) :
    (B * M * B⁻¹).trace = M.trace := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  calc
    (B * M * B⁻¹).trace = (M * B⁻¹ * B).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = M.trace := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

-- Project 04 · P.M35388 · lines 17–21 · adapted
/-- Anticommutation makes the trace equal to its negative, even in characteristic two. -/
theorem two_mul_trace_eq_zero {M : Matrix n n F} (hB : B.det ≠ 0) (h : M * B = -(B * M)) :
    2 * M.trace = 0 := by
  have hneg := trace_mul_mul_inv M hB
  rw [h, Matrix.neg_mul, Matrix.trace_neg, trace_conj M hB] at hneg
  rw [two_mul]
  exact neg_eq_iff_add_eq_zero.mp hneg

end

-- Project 04 · P.M35388 · lines 8–22 · adapted
/-- Away from characteristic two, we can cancel the factor of two. -/
theorem trace_eq_zero_of_anticommute {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (h2 : (2 : F) ≠ 0) {B M : Matrix n n F} (hB : B.det ≠ 0) (h : M * B = -(B * M)) :
    M.trace = 0 := by
  exact (mul_eq_zero.mp (two_mul_trace_eq_zero hB h)).resolve_left h2

end AnticommutingTrace
