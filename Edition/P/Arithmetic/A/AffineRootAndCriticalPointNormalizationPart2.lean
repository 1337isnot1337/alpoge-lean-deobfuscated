/- Reading edition
Rescales a polynomial to place a root at one, bounds transformed critical distances from
below and expresses the new coefficients through Hasse derivatives.
-/

module
public import P.Arithmetic.P.PowerSeriesRootBoundAssemblyPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
namespace RootRescalingAtNearestCriticalPoint
open Polynomial

variable {L : Type} [Field L]

theorem comp_affine_eq_taylor_comp_scale (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_comp_affine_eq_hasse_deriv_mul_pow (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [comp_affine_eq_taylor_comp_scale, comp_C_mul_X_coeff, taylor_coeff]

theorem eval_derivative_comp_affine (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem eval_comp_affine_one (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end RootRescalingAtNearestCriticalPoint

open Polynomial RootRescalingAtNearestCriticalPoint in
theorem rescaled_nearest_root : RootRescalingAtNearestCriticalPoint := by
  intro L _ w g x a hx hax hEval
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [eval_comp_affine_one, hx], ?_, ?_, ?_, coeff_comp_affine_eq_hasse_deriv_mul_pow g a (x - a)⟩
  · rw [eval_derivative_comp_affine]
    congr 2
    ring
  · intro h
    have := hEval x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [eval_derivative_comp_affine] at hb
    have hDerivativeEvalZero : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := hEval _ hDerivativeEvalZero
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
