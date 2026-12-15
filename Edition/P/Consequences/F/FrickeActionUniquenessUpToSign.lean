/- Reading edition
Shows that invertible matrices realizing the same transformation of Fricke values agree up
to sign when the target j-invariant differs from 0 and 1728.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.L.LatticeDiscriminantNonvanishing

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem eq_one_or_neg_one_of_mul_vec_sign {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have hTLowerZero : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hTUpperZero : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hTLowerZero, hTUpperZero] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, hTLowerZero, hTUpperZero]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hTLowerZero, hTUpperZero] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, hTLowerZero, hTUpperZero]

theorem FrickeCompatible.eq_or_neg_of_det_ne_zero {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : modularJ τ₂ ≠ 0 ∧ modularJ τ₂ ≠ 1728) (hS : FrickeCompatible σ τ₁ τ₂ S)
    (hS' : FrickeCompatible σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : latticeDiscriminant τ₂ ≠ 0 := lattice_discriminant_ne_zero weierstrassP_surjective_and_fibers τ₂
  have hJEq : latticeJ τ₂ = modularJ τ₂ := j_invariant_core_facts.2.2.2.1 τ₂
  have hc₄ : latticeC4 τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← hJEq, latticeJ, h]
    simp
  have hC6Ne : latticeC6 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← hJEq, latticeJ, div_eq_iff hΔ, latticeDiscriminant, h]
    ring
  have hx : ∀ v, torsionWeierstrassP p (S'.mulVec v) τ₂ = torsionWeierstrassP p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [frickeFunction] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ hC6Ne) h
  have hMulVecSign : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases hWitness : v = 0
    · subst hWitness
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => hWitness (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => hWitness (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (modular_polynomial_facts.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases hMulVecSign v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have hSFactor : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases eq_one_or_neg_one_of_mul_vec_sign hT with h | h
  · left
    rw [hSFactor, h, Matrix.mul_one]
  · right
    rw [hSFactor, h, Matrix.mul_neg, Matrix.mul_one]

end ArithmeticResults.DegreeTheory
