import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
A simple root modulo an ideal lifts in an adically complete ring. The Newton
correction stays in the ideal, preserves the residue of the derivative, and
squares the error ideal. Completeness supplies the limit; separatedness makes
its polynomial value exactly zero.
-/

set_option autoImplicit false

namespace AdicRootLifting

open Polynomial
open scoped Ring

variable {R : Type*} [CommRing R]

private noncomputable def newtonDisplacement (f : R[X]) (b : R) : R :=
  -(f.eval b * (f.derivative.eval b)⁻¹ʳ)

private theorem displacement_mem (J : Ideal R) (f : R[X]) (b : R)
    (residual : f.eval b ∈ J) : newtonDisplacement f b ∈ J :=
  J.neg_mem (J.mul_mem_right _ residual)

private theorem unitOfUnitModulo (I : Ideal R) [IsAdicComplete I R] {d : R}
    (unitModI : IsUnit (Ideal.Quotient.mk I d)) : IsUnit d := by
  obtain ⟨inverseModI, inverseEq⟩ := isUnit_iff_exists_inv.mp unitModI
  obtain ⟨inverse, rfl⟩ := Ideal.Quotient.mk_surjective inverseModI
  have productError : d * inverse - 1 ∈ I := by
    apply Ideal.Quotient.eq.mp
    simpa only [map_mul, map_one] using inverseEq
  -- Completeness puts I in the Jacobson radical, so a product congruent to
  -- one modulo I is already a unit in the ring.
  exact isUnit_of_mul_isUnit_left
    (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot I productError))

private theorem newtonSquaresResidual (I : Ideal R) (f : R[X]) (b : R) (k : ℕ)
    (unitDerivative : IsUnit (f.derivative.eval b)) (residual : f.eval b ∈ I ^ k) :
    f.eval (b + newtonDisplacement f b) ∈ I ^ (2 * k) := by
  let δ := newtonDisplacement f b
  have linearCancellation : f.derivative.eval b * δ + f.eval b = 0 := by
    rw [show δ = -(f.eval b * (f.derivative.eval b)⁻¹ʳ) from rfl, mul_neg,
      mul_left_comm, Ring.mul_inverse_cancel _ unitDerivative, mul_one, neg_add_cancel]
  obtain ⟨q, expansion⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add b δ
  -- The constant and linear terms cancel, leaving q times the square of δ.
  change f.eval (b + δ) ∈ I ^ (2 * k)
  rw [← expansion, add_assoc, linearCancellation, add_zero, pow_mul' I 2 k]
  exact ((I ^ k) ^ 2).mul_mem_left q (Ideal.pow_mem_pow (displacement_mem (I ^ k) f b residual) 2)

/-- Lift a root without requiring the polynomial to be monic or the quotient to be a field. -/
theorem existsRootOfUnitDerivativeMod (I : Ideal R) [IsAdicComplete I R]
    (f : R[X]) (a₀ : R) (rootModI : f.eval a₀ ∈ I)
    (derivativeModI : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b + newtonDisplacement f b
  have step (n : ℕ) : c (n + 1) = c n + newtonDisplacement f (c n) := rfl
  -- The entire sequence stays in the original residue class.
  have sameResidue : ∀ n : ℕ, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have residual : f.eval (c n) ∈ I := SModEq.zero.mp ((ih.eval f).trans (SModEq.zero.mpr rootModI))
      have sameStep : c (n + 1) ≡ c n [SMOD I] := by
        apply SModEq.sub_mem.mpr
        rw [step, add_sub_cancel_left]
        exact displacement_mem I f (c n) residual
      exact sameStep.trans ih
  have derivativeIsUnit (n : ℕ) : IsUnit (f.derivative.eval (c n)) := by
    apply unitOfUnitModulo I
    rw [SModEq.idealQuotientMk.mp ((sameResidue n).eval f.derivative)]
    exact derivativeModI
  -- One extra power per iterate suffices for convergence; the Newton step
  -- actually yields twice the old exponent.
  have residualOrder (n : ℕ) : f.eval (c n) ∈ I ^ (n + 1) := by
    induction n with
    | zero =>
      change f.eval a₀ ∈ I ^ (0 + 1)
      simpa only [Nat.zero_add, pow_one] using rootModI
    | succ n ih =>
      rw [step]
      exact Ideal.pow_le_pow_right (by omega) (newtonSquaresResidual I f (c n) (n + 1) (derivativeIsUnit n) ih)
  have tailDifference (m k : ℕ) : c (m + k) - c m ∈ I ^ m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = m + k + 1 by omega,
        ← sub_add_sub_cancel (c (m + k + 1)) (c (m + k)) (c m), step (m + k), add_sub_cancel_left]
      exact (I ^ m).add_mem
        (Ideal.pow_le_pow_right (by omega) (displacement_mem _ f _ (residualOrder (m + k)))) ih
  -- Completeness supplies an element congruent to c n modulo I^n for every n.
  obtain ⟨a, limitAgreement⟩ := IsPrecomplete.prec' c (by
    intro m n le
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    exact (SModEq.sub_mem.mpr (tailDifference m k)).symm)
  have congruentToLimit (n : ℕ) : c n ≡ a [SMOD I ^ n] := by
    simpa only [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] using limitAgreement n
  refine ⟨a, ?_, ?_⟩
  · -- Every power of the ideal contains f(a); separatedness now gives f(a) = 0.
    show f.eval a = 0
    apply IsHausdorff.haus' (I := I)
    intro n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    exact ((congruentToLimit n).symm.eval f).trans
      (SModEq.zero.mpr (Ideal.pow_le_pow_right (Nat.le_succ n) (residualOrder n)))
  · have limitResidue : a ≡ c 1 [SMOD I] := by
      simpa only [pow_one] using (congruentToLimit 1).symm
    exact SModEq.sub_mem.mp (limitResidue.trans (sameResidue 1))

end AdicRootLifting
