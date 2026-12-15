/- Reading edition
Constructs the formal Taylor series algebra homomorphism induced by a derivation and
evaluation map, proving compatibility with derivatives, arithmetic operations, scalars,
and elements with unit derivative.
-/

module

public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace TaylorSeriesHom

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def taylorSeries2 (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem coeff_taylor_series (f : K) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries2 D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [taylorSeries2]

theorem derivative_taylor_series (f : K) :
    PowerSeries.derivative (R := L) (taylorSeries2 D x f) = taylorSeries2 D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_taylor_series, coeff_taylor_series, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem taylor_series_add (f g : K) : taylorSeries2 D x (f + g) = taylorSeries2 D x f + taylorSeries2 D x g := by
  ext n
  simp [coeff_taylor_series, iterate_map_add, smul_add]

theorem taylor_series_mul (f g : K) : taylorSeries2 D x (f * g) = taylorSeries2 D x f * taylorSeries2 D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [coeff_taylor_series]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, derivative_taylor_series,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, taylor_series_add, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, derivative_taylor_series, derivative_taylor_series, smul_eq_mul,
      smul_eq_mul, map_add]

theorem taylor_series_algebraMap (c : k) :
    taylorSeries2 D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [coeff_taylor_series]
  · rw [coeff_taylor_series, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def taylorSeriesHom : K →ₐ[k] PowerSeries L where
  toFun := taylorSeries2 D x
  map_one' := by simpa using taylor_series_algebraMap D x 1
  map_mul' := taylor_series_mul D x
  map_zero' := by simpa using taylor_series_algebraMap D x 0
  map_add' := taylor_series_add D x
  commutes' c := by
    rw [taylor_series_algebraMap]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem taylorRingHom_apply2 (f : K) : taylorSeriesHom D x f = taylorSeries2 D x f := rfl

theorem taylorRingHom_of_deriv_eq_one {t : K} (ht : D t = 1) :
    taylorSeriesHom D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [taylorRingHom_apply2, coeff_taylor_series, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end TaylorSeriesHom
end ArithmeticResults.Curves2
