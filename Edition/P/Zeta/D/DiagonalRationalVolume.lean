/- Reading edition
Computes the rational volume of a graded sum of generated subspaces under an invertible
diagonal rational matrix as a sum over the pieces, under the stated generation hypotheses.
-/

module

public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.B.BlockDiagonalAndJointVolumeBounds
public import P.Auxiliary.S.SubobjectMembershipCharacterizations
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.DiagonalVolume

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel Matrix

variable {A : ArithmeticModel} (d : DegreeTheory A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rationalVolume_diagonal_eq_sum {U : ι → A.M.Sub Unit} (hU : ∀ i, A.Generated (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.rationalVolume (LocalModels.productSub U) (Matrix.diagonal w) = ∑ i, FiniteRankModel.size2 (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [ArithmeticModel.ConeFamilies.sigmaTensor_eq_perm_stack, hdiag, d.rationalVolume_reindex e e (ArithmeticModel.generated_stack hU) (Matrix.blockDiagonal t),
    FourPointHeights.rationalVolume_stack_blockDiagonal d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.rationalVolume_smul (hU j) 1 (hw j), d.rationalVolume_one (hU j), SubmoduleModel.Sub.map_one2, zero_add]

end ZetaTheory.Probabilistic.DiagonalVolume
