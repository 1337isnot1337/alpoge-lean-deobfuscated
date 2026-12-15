/- Reading edition
Proves that renaming variables by an invertible matrix action leaves the derivative
polynomial unchanged when the index sets transform compatibly, via reindexing the sum over
matrices.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open Matrix MvPolynomial

namespace DerivPolynomialMatrixInvariant

variable {p : ℕ}

private theorem vec_mul_injective_of_is_unit {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have hDetAux4 : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g hDetAux4] using h

private theorem mul_row_eq_vec_mul (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem varMatrixAction_comp_varMap (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    varMatrixAction g ∘ weierstrassVarMap h v = weierstrassVarMap h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem rename_action_rename_varMap (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (varMatrixAction g) (rename (weierstrassVarMap h v) P) = rename (weierstrassVarMap h (v ᵥ* g)) P := by
  rw [rename_rename, varMatrixAction_comp_varMap]

end DerivPolynomialMatrixInvariant

open DerivPolynomialMatrixInvariant in
theorem deriv_polynomial_matrix_invariant_holds : DerivPolynomialMatrixInvariant := by
  intro p _ Q N S b a k g hg hS
  have hinj := vec_mul_injective_of_is_unit hg
  obtain ⟨u, rfl⟩ := hg
  unfold derivativePolynomial
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, rename_action_rename_varMap, mul_row_eq_vec_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
