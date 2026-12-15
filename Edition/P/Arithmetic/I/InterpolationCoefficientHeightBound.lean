/- Reading edition
Uses generic Vandermonde determinants and Cramer's rule to bound heights of interpolation
coefficients linearly in the heights of distinct nodes and the interpolated values.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.H.HeightBoundsForRationalExpressions
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PrimitiveElementSpecialization2

private noncomputable def genericVandermonde (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def genericVandermondeDet (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (genericVandermonde n).det

private noncomputable def cramerNumerator (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((genericVandermonde n).updateCol j fun k => X (Sum.inr k)).det

private theorem det_updateCol_mulVec {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem aeval_genericVandermondeDet {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (genericVandermondeDet n) = (Matrix.vandermonde r).det := by
  rw [genericVandermondeDet, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [genericVandermonde, Matrix.vandermonde_apply]

private theorem aeval_cramerNumerator {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (cramerNumerator n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [cramerNumerator, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [genericVandermonde, hk, Matrix.vandermonde_apply]

theorem logHeight_interpolation_coeff_le (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨hDegBound, hHeightBound, hCoeffBound, hD⟩ := PartialSpecialization.logHeight_aeval_le3 (genericVandermondeDet n)
  choose coeff3 EN hENNonneg hN using fun j : Fin n => PartialSpecialization.logHeight_aeval_le3 (cramerNumerator n j)
  refine ⟨hDegBound + ∑ j, |coeff3 j|, hHeightBound + ∑ j, EN j, add_nonneg hCoeffBound (Finset.sum_nonneg fun j _ => hENNonneg j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have hVandermondeNe : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (cramerNumerator n j) * (aeval (Sum.elim r s) (genericVandermondeDet n))⁻¹ := by
    rw [aeval_cramerNumerator, aeval_genericVandermondeDet, det_updateCol_mulVec _ γ s hmul j]
    field_simp
  have h1 : coeff3 j ≤ ∑ i, |coeff3 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (coeff3 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => hENNonneg i) (Finset.mem_univ j)
  have hWeightNonneg : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have hNApp := hN j E (Sum.elim r s)
  have hDApp := hD E (Sum.elim r s)
  rw [hsum] at hNApp hDApp
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 hWeightNonneg, mul_le_mul_of_nonneg_right h2 hS]

end ArithmeticCore.ImportedLogarithmicSpecialAck.PrimitiveElementSpecialization2
