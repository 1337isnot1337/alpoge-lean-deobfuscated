import RationalAbc.LocalEstimate.WeightAction
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Weyl matrix reverses the weight indices

The matrix exchanging the coordinate lines conjugates a diagonal
matrix to its inverse. On a weight block this compares the characters
t ↦ t^(−2i−1) and t ↦ t^(2j+1). Over an infinite field they differ
unless i = −1 − j. Thus the Weyl matrix carries weight j onto weight
−1 − j.

This derives the reversal needed at P.M83111 lines 136–140 directly
from the torus law in P.M33961 line 37 over infinite K.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace Matrix Filter
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ)

private theorem swap_scale (t : Kˣ) :
    torus t * targetFrame OnePoint.infty = targetFrame OnePoint.infty * torus t⁻¹ := by
  ext i j
  change ((torus t).1 * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) i j = ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * (torus t⁻¹).1) i j
  fin_cases i <;> fin_cases j <;> simp [torus, Matrix.mul_apply, Fin.sum_univ_two]

variable [Infinite K]

open Polynomial in
private theorem distinguish (a b : ℤ) (hne : a ≠ b) : ∃ t : Kˣ, (t : K) ^ a ≠ (t : K) ^ b := by
  suffices h : ∀ i j : ℤ, i < j → ∃ t : Kˣ, (t : K) ^ i ≠ (t : K) ^ j by
    rcases hne.lt_or_gt with hab | hba
    · exact h a b hab
    obtain ⟨t, ht⟩ := h b a hba
    exact ⟨t, ht.symm⟩
  intro i j hij
  have pos : 0 < (j - i).toNat := by omega
  obtain ⟨t, ht, nonzero⟩ := ((eventually_eval_ne_zero_cofinite
    (X_pow_sub_C_ne_zero pos (1 : K))).and (eventually_cofinite_ne 0)).exists
  refine ⟨Units.mk0 t nonzero, fun eq => ht ?_⟩
  change t ^ i = t ^ j at eq
  rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, ← zpow_natCast,
    Int.toNat_of_nonneg (by omega), zpow_sub₀ nonzero, eq, div_self (zpow_ne_zero _ nonzero)]

include A

theorem swap_block (i j : ℤ) (ne : i ≠ -1 - j) :
    P.π i * (ρ (targetFrame OnePoint.infty)).1 * P.π j = 0 := by
  let w : SpecialLinearGroup (Fin 2) K := targetFrame OnePoint.infty
  obtain ⟨t, ht⟩ := distinguish (K := K) (-2 * i - 1) (2 * j + 1) (by omega)
  have swap : (ρ (torus t)).1 * (ρ w).1 = (ρ w).1 * (ρ (torus t⁻¹)).1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, swap_scale]
  have h := congrArg (fun f => P.π i * f * P.π j) swap
  change P.π i * ((ρ (torus t)).1 * (ρ w).1) * P.π j =
    P.π i * ((ρ w).1 * (ρ (torus t⁻¹)).1) * P.π j at h
  rw [A.scale, A.scale, ← mul_assoc, P.mul_diagonal, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc (P.π i) (ρ w).1, mul_assoc (P.π i * (ρ w).1), P.diagonal_mul,
    mul_smul_comm, Units.val_inv_eq_inv_val, _root_.inv_zpow, ← _root_.zpow_neg,
    show -(-2 * j - 1) = 2 * j + 1 by ring] at h
  exact (_root_.smul_eq_zero.mp (show ((t : K) ^ (-2 * i - 1) - (t : K) ^ (2 * j + 1)) •
    (P.π i * (ρ w).1 * P.π j) = 0 by rw [sub_smul, h, sub_self])).resolve_left (sub_ne_zero.2 ht)

theorem swap_projection (j : ℤ) :
    (ρ (targetFrame OnePoint.infty)).1 * P.π j =
      P.π (-1 - j) * (ρ (targetFrame OnePoint.infty)).1 := by
  let W := (ρ (targetFrame OnePoint.infty)).1
  have col : P.π (-1 - j) * W * P.π j = W * P.π j := by
    refine P.ext_rows fun i => ?_
    rw [← mul_assoc, ← mul_assoc, P.proj_mul, ← mul_assoc]
    split_ifs with h
    · rfl
    rw [zero_mul, zero_mul, A.swap_block i j h]
  refine P.ext_columns fun i => ?_
  rw [mul_assoc, P.proj_mul]
  split_ifs with h
  · subst i
    exact col.symm
  rw [mul_zero, A.swap_block _ _ (by omega)]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction
