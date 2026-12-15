/- Reading edition
Builds the conjugation representation γ ⊗ (γ⁻¹)ᵀ and its Lie algebra commutator action,
defines a polynomial Kronecker form from a complex structure, and proves it is positive
definite, equivariant, and compatible with derivatives.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

open scoped Kronecker

variable {g : ℕ}

private def negJMul (T : MatrixFamily g ℝ) : MatrixFamily g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def negMulJRight (T : MatrixFamily g ℝ) : MatrixFamily g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def symplecticEntryPoly (i k : hNLeMul3 g) : MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def rightJEntryPoly (l j : hNLeMul3 g) : MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def hodgePolyEntry (a b : hNLeMul3 g × hNLeMul3 g) : MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ :=
  symplecticEntryPoly a.1 b.1 * rightJEntryPoly b.2 a.2

private theorem evalHodgePoly_eq_kronecker (T : MatrixFamily g ℝ) :
    evalAtMatrix hodgePolyEntry T = negJMul T ⊗ₖ (negMulJRight T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [evalAtMatrix, hodgePolyEntry, symplecticEntryPoly, rightJEntryPoly, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, negJMul,
    negMulJRight, Matrix.neg_apply, Matrix.mul_apply]

private def kroneckerConjHom (g : ℕ) : SubFamily g →* Matrix (hNLeMul3 g × hNLeMul3 g) (hNLeMul3 g × hNLeMul3 g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def adjointLieRep (g : ℕ) : MatrixFamily g ℝ →ₗ[ℝ] Matrix (hNLeMul3 g × hNLeMul3 g) (hNLeMul3 g × hNLeMul3 g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem conjugationRep_mulVec (γ : SubFamily g) (b : MatrixFamily g ℤ) :
    kroneckerConjHom g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [kroneckerConjHom, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem adjointLieRep_mulVec (a b : MatrixFamily g ℝ) :
    adjointLieRep g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [adjointLieRep, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem kronecker_posDef (T : MatrixFamily g ℝ) (hT : isPositiveComplexStructure T) :
    (negJMul T ⊗ₖ (negMulJRight T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have hTPosDef : (negJMul T).PosDef := hpos
  have hmul : negJMul T * negMulJRight T = 1 := by
    simp only [negJMul, negMulJRight, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact hTPosDef.kronecker hTPosDef.inv.transpose

private theorem conjugationRep_intCast (γ : SubFamily g) :
    (kroneckerConjHom g γ).map (Int.cast : ℤ → ℝ) = repMatrix ℝ γ ⊗ₖ (repMatrix ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [kroneckerConjHom, repMatrix]

private theorem mem_symplecticGroup (γ : SubFamily g) : repMatrix ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have hJMapReal : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [repMatrix, Matrix.map_mul_intCast, transpose_map, hJMapReal] using h

private theorem inv_mul_cast_eq_one (γ : SubFamily g) : repMatrix ℝ γ⁻¹ * repMatrix ℝ γ = 1 := by
  simp only [repMatrix]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem kronecker_congr_invariant (A C T : MatrixFamily g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (negJMul (A * T * C) ⊗ₖ (negMulJRight (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      negJMul T ⊗ₖ (negMulJRight T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [negJMul, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (negMulJRight (A * T * C))ᵀ * Cᵀ = (C * negMulJRight (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [negMulJRight, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem hodgeForm_equivariant (γ : SubFamily g) (T : MatrixFamily g ℝ) :
    ((kroneckerConjHom g γ).map (Int.cast : ℤ → ℝ))ᵀ * evalAtMatrix hodgePolyEntry (conjAction3 ℝ γ T) *
      (kroneckerConjHom g γ).map (Int.cast : ℤ → ℝ) = evalAtMatrix hodgePolyEntry T := by
  rw [conjugationRep_intCast, evalHodgePoly_eq_kronecker, evalHodgePoly_eq_kronecker]
  exact kronecker_congr_invariant _ _ T (inv_mul_cast_eq_one γ) (SymplecticGroup.mem_iff'.mp (mem_symplecticGroup γ))
    (SymplecticGroup.mem_iff.mp (mem_symplecticGroup γ⁻¹))

private theorem matrixDeriv_kronecker2 (F : Point3 g → MatrixFamily g ℝ) (v w : Point3 g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    hNoPrimeFactor ℝ (fun y => negJMul (F y) ⊗ₖ (negMulJRight (F y))ᵀ) v w =
      negJMul (hNoPrimeFactor ℝ F v w) ⊗ₖ (negMulJRight (F v))ᵀ + negJMul (F v) ⊗ₖ (negMulJRight (hNoPrimeFactor ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [hNoPrimeFactor, of_apply, kroneckerMap_apply, transpose_apply, negJMul, negMulJRight,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem kronecker_deriv_identity (T D : MatrixFamily g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    negJMul D ⊗ₖ (negMulJRight T)ᵀ + negJMul T ⊗ₖ (negMulJRight D)ᵀ =
      negJMul T ⊗ₖ (negMulJRight T)ᵀ * adjointLieRep g (-(T * D)) := by
  have hMulNegTD : negJMul T * -(T * D) = negJMul D := by
    simp only [negJMul, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have hNegTDMul : -(T * D) * negMulJRight T = -negMulJRight D := by
    have hAntiCommDT : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [negMulJRight, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, hAntiCommDT, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [adjointLieRep, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [hMulNegTD, ← transpose_mul, hNegTDMul]
  ext a b
  simp [kroneckerMap_apply]

theorem adjoint_representation_exists : AdjointRepresentationFromInputs := by
  intro _ hJ1 _ hHyp hCond g
  refine ⟨{ ρ := kroneckerConjHom g, rep2 := adjointLieRep g, Hp := hodgePolyEntry, pos := ?_, inv := ?_, shiftDerivation := ?_ },
    conjugationRep_mulVec, adjointLieRep_mulVec⟩
  · intro v hWitness
    rw [evalHodgePoly_eq_kronecker]
    exact kronecker_posDef _ (hJ1 g (sym v) hWitness).2.1
  · intro γ v hWitness
    rw [((hHyp g).2.2 γ).2 v hWitness]
    exact hodgeForm_equivariant γ (imagPartMatrix v)
  · intro v hWitness w
    obtain ⟨hI, hpp⟩ := hCond g v hWitness w
    have hsq : imagPartMatrix v * imagPartMatrix v = -1 := (hJ1 g (sym v) hWitness).2.1.1
    have hD : hNoPrimeFactor ℝ imagPartMatrix v w * imagPartMatrix v + imagPartMatrix v * hNoPrimeFactor ℝ imagPartMatrix v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => imagPartMatrix y a b) v := fun a b =>
      ((hHyp g).2.1 a b v hWitness).differentiableAt
    simp_rw [evalHodgePoly_eq_kronecker]
    rw [matrixDeriv_kronecker2 imagPartMatrix v w hdiff, hI]
    exact kronecker_deriv_identity _ _ hsq hD

end Siegel2.AnalyticUniformization
