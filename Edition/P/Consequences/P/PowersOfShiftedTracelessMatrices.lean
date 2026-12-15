/- Reading edition
Expresses (t·1 + J)ᵏ for an anisotropic traceless J as P(t)·1 + Q(t)·J with recursively
defined polynomials, tracking degrees and showing Q has leading coefficient k.
-/

module
public import P.Consequences.A.AnisotropicTracelessMatrixFacts

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def powerCoeffPolys (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (powerCoeffPolys d k).1 + C d * (powerCoeffPolys d k).2, (powerCoeffPolys d k).1 + X * (powerCoeffPolys d k).2)

private theorem pow_add_scalar_eq (hIndexJ : IsAnisotropicTraceless J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (powerCoeffPolys (-J.det) k).1.eval t • 1 + (powerCoeffPolys (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [powerCoeffPolys]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [powerCoeffPolys, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      IsAnisotropicTraceless.sq_eq_neg_det_smul hIndexJ, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem powerCoeffPolys_degree (d : ZMod p) (k : ℕ) :
    (powerCoeffPolys d k).1.natDegree ≤ k ∧ (powerCoeffPolys d k).1.coeff k = 1 ∧
      (powerCoeffPolys d k).2.natDegree ≤ k - 1 ∧ (powerCoeffPolys d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [powerCoeffPolys]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, hDenPos⟩ := ih
    rcases k with _ | m
    · simp [powerCoeffPolys]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ hDenPos ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [powerCoeffPolys, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [powerCoeffPolys, coeff_add, coeff_X_mul, hPc, hDenPos]
        push_cast
        ring

theorem IsAnisotropicTraceless.exists_polynomials_add_scalar_pow (hIndexJ : IsAnisotropicTraceless J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (powerCoeffPolys_degree _ k).2.2.1, (powerCoeffPolys_degree _ k).2.2.2, pow_add_scalar_eq hIndexJ k⟩

end ArithmeticResults.DegreeTheory
