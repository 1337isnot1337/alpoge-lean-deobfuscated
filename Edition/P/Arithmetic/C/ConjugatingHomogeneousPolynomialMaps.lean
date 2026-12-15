/- Reading edition
Constructs transformed polynomial pairs by linear substitution and matrix multiplication,
verifies homogeneity and evaluation, and obtains conjugates under invertible matrices.
-/

module
public import P.Arithmetic.C.ConjugationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

namespace ConjugateExists

variable {F : Type} [Field F]

def linearFormOfRow (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) : MvPolynomial (Fin 2) F :=
  ∑ k, C (B i k) * X k

theorem linearFormPolynomial_isHomogeneous (B : Matrix (Fin 2) (Fin 2) F) (i : Fin 2) :
    (linearFormOfRow B i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C (Fin 2) (B i k)).mul (isHomogeneous_X F k)

theorem aeval_linearFormOfRow {R : Type} [CommRing R] [Algebra F R] (B : Matrix (Fin 2) (Fin 2) F)
    (x : Fin 2 → R) (i : Fin 2) :
    aeval x (linearFormOfRow B i) = ((B.map (algebraMap F R)).mulVec x) i := by
  simp [linearFormOfRow, Matrix.mulVec, dotProduct, Matrix.map_apply]

def transformForms (A B : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 → MvPolynomial (Fin 2) F) (e : Fin 2) :
    MvPolynomial (Fin 2) F :=
  ∑ j, C (A e j) * bind₁ (linearFormOfRow B) (p j)

theorem transformForms_isHomogeneous {δ : ℕ} (A B : Matrix (Fin 2) (Fin 2) F)
    {p : Fin 2 → MvPolynomial (Fin 2) F} (hp : ∀ j, (p j).IsHomogeneous δ) (e : Fin 2) :
    (transformForms A B p e).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h : (bind₁ (linearFormOfRow B) (p j)).IsHomogeneous (1 * δ) :=
    (hp j).aeval _ (linearFormPolynomial_isHomogeneous B)
  simpa using (isHomogeneous_C (Fin 2) (A e j)).mul h

theorem aeval_transformForms {R : Type} [CommRing R] [Algebra F R] (A B : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 → MvPolynomial (Fin 2) F) (y : Fin 2 → R) :
    (fun e => aeval y (transformForms A B p e)) =
      (A.map (algebraMap F R)).mulVec (fun j => aeval ((B.map (algebraMap F R)).mulVec y) (p j)) := by
  funext e
  simp only [transformForms, map_sum, map_mul, aeval_C, aeval_bind₁, aeval_linearFormOfRow, Matrix.mulVec,
    dotProduct, Matrix.map_apply]
  rfl

end ConjugateExists

open ConjugateExists in
theorem exists_conjugate : ConjugateExists := by
  intro F _ δ f M
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F) with hA
  set B : Matrix (Fin 2) (Fin 2) F := ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hAB : A * B = 1 := by
    rw [hA, hB, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  refine ⟨⟨transformForms A B f.form, transformForms_isHomogeneous A B f.homogeneous, fun y hy => ?_⟩, fun x => ?_⟩
  · set φ := algebraMap F (AlgebraicClosure F)
    have hMulVecAevalZero : (A.map φ).mulVec (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      rw [← aeval_transformForms]
      exact funext hy
    have hz : (fun j => aeval ((B.map φ).mulVec y) (f.form j)) = 0 := by
      have := congrArg (B.map φ).mulVec hMulVecAevalZero
      rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ φ.map_zero φ.map_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hCoprime := f.coprime _ (fun j => congrFun hz j)
    have := congrArg (A.map φ).mulVec hCoprime
    rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, hAB, Matrix.map_one _ φ.map_zero φ.map_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · have h := aeval_transformForms (R := F) A B f.form (A.mulVec x)
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h
    rw [← hA]
    show (fun e => eval (A.mulVec x) (transformForms A B f.form e)) = A.mulVec (fun j => eval x (f.form j))
    exact h

end ArithmeticCore.UniformDegreeBound2
