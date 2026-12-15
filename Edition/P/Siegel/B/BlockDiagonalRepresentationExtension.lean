/- Reading edition
Proves that block-diagonal copies commute with polynomial evaluation and matrix
derivatives, equal Kronecker products with the identity, and uses this to extend a
representation to a block-diagonal one.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma evalMatrix_blockDiag_eq (Hp : p → p → MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ) (J : MatrixFamily g ℝ) :
    evalAtMatrix (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => evalAtMatrix Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [evalAtMatrix, blockDiagonal_apply]
  · simp [evalAtMatrix, blockDiagonal_apply, h]

private lemma matrixFderiv_blockDiagonal_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    hNoPrimeFactor ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => hNoPrimeFactor ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [hNoPrimeFactor, blockDiagonal_apply]
  · simp [hNoPrimeFactor, blockDiagonal_apply, h]

private lemma blockDiagonal_const_eq_kronecker (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem block_diagonal_representation_exists : BlockDiagonalRepresentation := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            rep2 := { toFun := fun a => blockDiagonal fun _ : q => R.rep2 a
                      map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                      map_smul' := fun c a => by
                        simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.rep2 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, shiftDerivation := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v hWitness
    rw [evalMatrix_blockDiag_eq, blockDiagonal_const_eq_kronecker]
    exact (R.pos v hWitness).kronecker PosDef.one
  · intro γ v hWitness
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [evalMatrix_blockDiag_eq, evalMatrix_blockDiag_eq, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v hWitness]
  · intro v hWitness w
    simp only [evalMatrix_blockDiag_eq, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matrixFderiv_blockDiagonal_const, ← blockDiagonal_mul, R.shiftDerivation v hWitness w]

end Siegel2.AnalyticUniformization
