/- Reading edition
Proves theta values and gradients at rational characteristics y/L are unchanged by
shifting the characteristic by 2L times an integer vector, through reindexing the
summation lattice.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex

private theorem ex_add_int (z : ℂ) (m : ℤ) : ex (z + m) = ex z := by
  simp only [ex, mul_add, Complex.exp_add]
  have h : Complex.exp (2 * Real.pi * I * m) = 1 := by
    rw [show (2 * Real.pi * I * m : ℂ) = m * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h, mul_one]

private theorem shifted_index_diff {g L : ℕ} (y k : hNLeMul3 g → ℤ) (n : Fin g → ℤ) :
    (fun j => (((n + fun j => 2 * (L : ℤ) * k (.inr j)) j : ℤ) : ℂ) -
        ((y (.inr j) : ℂ) / L + 2 * L * k (.inr j))) =
      fun j => (n j : ℂ) - (y (.inr j) : ℂ) / L := by
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

private theorem thetaTerm_shift_invariant {g L : ℕ} (τ : CoordinateFamily g) (y k : hNLeMul3 g → ℤ) (hL : 0 < L) (n : Fin g → ℤ) :
    thetaTerm7 τ (fun i => (y i : ℂ) / L + 2 * L * k i) (n + fun j => 2 * (L : ℤ) * k (.inr j)) =
      thetaTerm7 τ (fun i => (y i : ℂ) / L) n := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ (E E' : ℂ) (m : ℤ), E' = E + m → ex E' = ex E := by
    rintro E E' m rfl
    exact ex_add_int E m
  simp only [thetaTerm7, shifted_index_diff]
  refine key _ _ (∑ j, (2 * L * n j * k (.inl j) - y (.inr j) * k (.inl j) + k (.inr j) * y (.inl j) +
    2 * L ^ 2 * k (.inr j) * k (.inl j))) ?_
  rw [add_assoc, add_assoc, add_assoc]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

theorem coordinate_identity : periodicity := by
  intro g L τ y k hL
  set c : Fin g → ℤ := fun j => 2 * (L : ℤ) * k (.inr j)
  constructor
  · rw [complexEquality, complexEquality, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    exact tsum_congr fun n => thetaTerm_shift_invariant τ y k hL n
  · funext j
    rw [thetaGradient, thetaGradient, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    refine tsum_congr fun n => ?_
    rw [thetaTerm_shift_invariant τ y k hL n]
    congr 1
    exact congrFun (shifted_index_diff (L := L) y k n) j

end Siegel2.AnalyticUniformization
