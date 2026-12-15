/- Reading edition
Proves a Cramer-rule identity relating sums of updated-row determinants to an
inverse-matrix linear substitution, yielding the Cramer substitution identity for
homogeneous polynomials.
-/

module
public import P.AbelianHeights.T.TensorPowerSeparationInterfaces
public import P.Arithmetic.H.HeightBoundForScaledHomogeneousRoots

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SubstitutionHeightReduction

open MvPolynomial Matrix

theorem cramer_substitution_sum {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with hADef
  set matA : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with hCeilBound3
  set matLambda : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with hLambdaCont
  set lambdaInvCast : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with hLambdaInvCastDef
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with hHEstimate
  have hA : matA = Hc * matLambda := by
    ext a l
    simp [hCeilBound3, hADef, hHEstimate, hLambdaCont, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (matA.updateRow j' X).det with hKappaBound
  have hCramer : cramer matAᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer matAᵀ X
  rw [hCramer, det_transpose] at key
  have hinv : lambdaInvCastᵀ * matLambdaᵀ = 1 := by
    rw [← transpose_mul, hLambdaInvCastDef, hLambdaCont, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = matA.det • (lambdaInvCastᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => lambdaInvCastᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, hHEstimate, hLambdaInvCastDef, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem cramer_substitution_identity : CramerSubstitutionIdentity := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have hAevalEq : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (cramer_substitution_sum h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [hAevalEq]
  rw [ArithmeticCore.HeightUnderFieldExtension.aeval_mul_of_is_homogeneous14 hΨ, ← map_pow]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SubstitutionHeightReduction
