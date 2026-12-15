/- Reading edition
Shows that two anisotropic traceless matrices of equal determinant commuting with the same
nonscalar matrix agree up to sign when p ≠ 2.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
import P.Consequences.C.CentralizersOfTwoByTwoMatrices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem eq_or_neg_of_common_centralizer (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : IsAnisotropicTraceless J) (hJ' : IsAnisotropicTraceless J') (hDetAux4 : J'.det = J.det) (hgStep : g * J = J * g)
    (hJRel2 : g * J' = J' * g) (hg : ¬ IsScalarMatrix g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have hDetNe18 : J.det ≠ 0 := by simpa using hIndexJ.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have hStepError : c * 2 = 0 := by simpa [Matrix.trace_smul] using hIndexJ.1
    have hc : c = 0 := (mul_eq_zero.mp hStepError).resolve_right two
    apply hDetNe18
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := eq_scalar_add_smul_of_commute hJs hgStep
  obtain ⟨u, v, huv⟩ := eq_scalar_add_smul_of_commute hgs hJRel2.symm
  have hJPrimeEq : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have hStepError : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [hJPrimeEq] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, hIndexJ.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp hStepError).resolve_right two
  rw [hc, zero_smul, zero_add] at hJPrimeEq
  have hw : (v * y) * (v * y) = 1 := by
    have := hDetAux4
    rw [hJPrimeEq, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right hDetNe18
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [hJPrimeEq, h, one_smul]
  · right
    rw [hJPrimeEq, h, neg_one_smul]

end ArithmeticResults.DegreeTheory
