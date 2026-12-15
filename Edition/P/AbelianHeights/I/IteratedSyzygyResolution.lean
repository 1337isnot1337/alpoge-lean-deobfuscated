/- Reading edition
Builds a graded complex from a homogeneous matrix by repeatedly choosing homogeneous
syzygy matrices, giving a resolution whose first differential is the given matrix and
which is exact everywhere.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial

private structure HomogeneousMatrixStep (ι B : Type u) [CommRing B] where
  currentStep : ℕ
  rankStep : ℕ
  prevStep : Fin currentStep → ℤ
  nextStep : Fin rankStep → ℤ
  mat : Matrix (Fin currentStep) (Fin rankStep) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = nextStep l - prevStep k ∧ (mat k l).IsHomogeneous n

namespace HomogeneousMatrixStep

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def syzygyRank (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) : ℕ :=
  (hS ι B M.currentStep M.rankStep M.mat M.prevStep M.nextStep M.isHomogeneous).choose

private theorem exists_syzygy_matrix (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    ∃ (coeffs9 : Fin (M.syzygyRank hS) → ℤ) (D' : Matrix (Fin M.rankStep) (Fin (M.syzygyRank hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = coeffs9 l - M.nextStep k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.currentStep M.rankStep M.mat M.prevStep M.nextStep M.isHomogeneous).choose_spec

private def syzygyTwist (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    Fin (M.syzygyRank hS) → ℤ :=
  (M.exists_syzygy_matrix hS).choose

private def syzygyMatrix2 (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    Matrix (Fin M.rankStep) (Fin (M.syzygyRank hS)) (MvPolynomial ι B) :=
  (M.exists_syzygy_matrix hS).choose_spec.choose

private theorem syzygyMatrix_spec (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    (∀ k l, M.syzygyMatrix2 hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.syzygyTwist hS l - M.nextStep k ∧
      (M.syzygyMatrix2 hS k l).IsHomogeneous n) ∧
    M.mat * M.syzygyMatrix2 hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.syzygyMatrix2 hS).mulVec u = v :=
  (M.exists_syzygy_matrix hS).choose_spec.choose_spec

private def nextStage2 (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    HomogeneousMatrixStep ι B where
  currentStep := M.rankStep
  rankStep := M.syzygyRank hS
  prevStep := M.nextStep
  nextStep := M.syzygyTwist hS
  mat := M.syzygyMatrix2 hS
  isHomogeneous := (M.syzygyMatrix_spec hS).1

private def iterateStep (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    ℕ → HomogeneousMatrixStep ι B
  | 0 => M
  | j + 1 => (M.iterateStep hS j).nextStage2 hS

private def toGradedComplex (hS : HomogeneousSyzygyExists.{u}) (M : HomogeneousMatrixStep ι B) :
    GradedFreeComplex ι B where
  rank j := (M.iterateStep hS j).currentStep
  twist j := (M.iterateStep hS j).prevStep
  diff j := (M.iterateStep hS j).mat
  homogeneous j := (M.iterateStep hS j).isHomogeneous
  diff_mul_diff j := ((M.iterateStep hS j).syzygyMatrix_spec hS).2.1

end HomogeneousMatrixStep

theorem exists_resolution_extending : ResolutionFromSyzygies.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : HomogeneousMatrixStep ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.toGradedComplex hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ hvMem
  exact ((M.iterateStep hS j).syzygyMatrix_spec hS).2.2 v hvMem

end ArithmeticCore.AbelianHeights2.AlgebraicTools
