/- Reading edition
Establishes algebraic identities for the complexification map, complex conjugation of
period matrices, and eigenvector relations showing the complex structure acts by ±i on the
inclusion and residue matrices.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints

noncomputable section
namespace Siegel2.ComplexStructureMatrixIdentities
open Matrix Complex
variable {g : ℕ}

theorem to_complex_mul (A B : MatrixFamily g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_add2 (A B : MatrixFamily g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem toC_sub2 (A B : MatrixFamily g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem toC_one : toC (1 : MatrixFamily g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem toC_transpose2 (A : MatrixFamily g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem toC_J : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem toC_injective2 : Function.Injective (toC : MatrixFamily g ℝ → MatrixFamily g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem toC_conj (A : MatrixFamily g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem frobeniusLift_involutive (τ : CoordinateFamily g) : conjugateTauMatrix (conjugateTauMatrix τ) = τ := by
  ext i j; simp [conjugateTauMatrix]

theorem inclusion_conj (τ : CoordinateFamily g) : (periodGraphInclusion τ).map (starRingEnd ℂ) = periodGraphInclusion (conjugateTauMatrix τ) := by
  ext i j; rcases i with i | i <;> simp [periodGraphInclusion, conjugateTauMatrix]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem quotient_conj (τ : CoordinateFamily g) : (periodGraphQuotient τ).map (starRingEnd ℂ) = periodGraphQuotient (conjugateTauMatrix τ) := by
  ext i j; rcases j with j | j <;> simp [periodGraphQuotient, conjugateTauMatrix]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem quotient_mul_inclusion_eq_zero (τ : CoordinateFamily g) : periodGraphQuotient τ * periodGraphInclusion τ = 0 := by
  simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]

theorem quotient_frob_mul_inclusion (τ : CoordinateFamily g) : periodGraphQuotient (conjugateTauMatrix τ) * periodGraphInclusion τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [conjugateTauMatrix, Complex.ext_iff]; ring

theorem quotient_mul_inclusion_frob (τ : CoordinateFamily g) : periodGraphQuotient τ * periodGraphInclusion (conjugateTauMatrix τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [conjugateTauMatrix, Complex.ext_iff]; ring

private theorem map_conj_toC_mul {κ : Type} [Fintype κ] (A : MatrixFamily g ℝ) (M : Matrix (SymplecticIndex g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toC_conj]

private theorem map_conj_smul {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem imInv_mul_im_complex {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem im_mul_imInv_complex {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem frobeniusLift_eq_sub (τ : CoordinateFamily g) : conjugateTauMatrix τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [conjugateTauMatrix, Complex.ext_iff]; ring

theorem split {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    periodGraphInclusion τ * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient (conjugateTauMatrix τ) -
      periodGraphInclusion (conjugateTauMatrix τ) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient τ = (2 * I) • 1 := by
  have hWY := imInv_mul_im_complex h
  have hYW := im_mul_imInv_complex h
  have hCancelIm : ∀ M : CoordinateFamily g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [periodGraphInclusion, periodGraphQuotient, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [frobeniusLift_eq_sub τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, hCancelIm, Matrix.mul_one, smul_zero] <;> abel

theorem J_mul_inclusion_eq_I_smul {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : toC (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ :=
  (((complex_structure_properties g).1 τ h).2.2.2.2 (hcLe2 τ)).2 rfl

theorem J_mul_inclusion_frob {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : toC (hcLe2 τ) * periodGraphInclusion (conjugateTauMatrix τ) = (-I) • periodGraphInclusion (conjugateTauMatrix τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (J_mul_inclusion_eq_I_smul h)
  simp only [map_conj_toC_mul, map_conj_smul, inclusion_conj, Complex.conj_I] at e
  exact e

theorem quotient_frob_mul_J {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ) = I • periodGraphQuotient (conjugateTauMatrix τ) := by
  have key : (2 * I) • (periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ)) = (2 * I) • (I • periodGraphQuotient (conjugateTauMatrix τ)) := by
    rw [← Matrix.mul_one (periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ)), ← Matrix.mul_smul, ← split h]
    have e1 : periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ) * (periodGraphInclusion τ * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient (conjugateTauMatrix τ)) =
        I • ((2 * I) • periodGraphQuotient (conjugateTauMatrix τ)) := by
      rw [show periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ) * (periodGraphInclusion τ * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient (conjugateTauMatrix τ)) =
        periodGraphQuotient (conjugateTauMatrix τ) * (toC (hcLe2 τ) * periodGraphInclusion τ) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient (conjugateTauMatrix τ) by
          simp only [Matrix.mul_assoc]]
      rw [J_mul_inclusion_eq_I_smul h, Matrix.mul_smul, quotient_frob_mul_inclusion, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, im_mul_imInv_complex h]; simp
    have e2 : periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ) * (periodGraphInclusion (conjugateTauMatrix τ) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient τ) = 0 := by
      rw [show periodGraphQuotient (conjugateTauMatrix τ) * toC (hcLe2 τ) * (periodGraphInclusion (conjugateTauMatrix τ) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient τ) =
        periodGraphQuotient (conjugateTauMatrix τ) * (toC (hcLe2 τ) * periodGraphInclusion (conjugateTauMatrix τ)) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient τ by
          simp only [Matrix.mul_assoc]]
      rw [J_mul_inclusion_frob h, Matrix.mul_smul, quotient_mul_inclusion_eq_zero]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem period_mul_toC_eq_neg_I_smul {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : periodGraphQuotient τ * toC (hcLe2 τ) = (-I) • periodGraphQuotient τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (quotient_frob_mul_J h)
  simp only [Matrix.map_mul, toC_conj, map_conj_smul, quotient_conj, frobeniusLift_involutive,
    Complex.conj_I] at e
  exact e

theorem real_eq_of_mul_inclusion_eq {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {A B : MatrixFamily g ℝ}
    (hAB : toC A * periodGraphInclusion τ = toC B * periodGraphInclusion τ) : A = B := by
  have hc : toC A * periodGraphInclusion (conjugateTauMatrix τ) = toC B * periodGraphInclusion (conjugateTauMatrix τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [map_conj_toC_mul, inclusion_conj] at e
    exact e
  apply toC_injective2
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem toC_realSlice_eq_add_conj (τ s : CoordinateFamily g) : toC (realSliceMatrix τ s) = residue_partition_sum_mem τ s + (residue_partition_sum_mem τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, realSliceMatrix, Complex.add_conj]

theorem residue_conj_eq (τ s : CoordinateFamily g) :
    (residue_partition_sum_mem τ s).map (starRingEnd ℂ) = periodGraphInclusion τ * s.map (starRingEnd ℂ) * periodGraphQuotient τ := by
  simp only [residue_partition_sum_mem, Matrix.map_mul, inclusion_conj, quotient_conj, frobeniusLift_involutive]

theorem period_mul_toC_mul (τ s : CoordinateFamily g) : periodGraphQuotient τ * toC (realSliceMatrix τ s) * periodGraphInclusion τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [toC_realSlice_eq_add_conj, residue_conj_eq, Matrix.mul_add, Matrix.add_mul]
  have e1 : periodGraphQuotient τ * residue_partition_sum_mem τ s * periodGraphInclusion τ =
      (periodGraphQuotient τ * periodGraphInclusion (conjugateTauMatrix τ)) * s * (periodGraphQuotient (conjugateTauMatrix τ) * periodGraphInclusion τ) := by simp only [residue_partition_sum_mem, Matrix.mul_assoc]
  have e2 : periodGraphQuotient τ * (periodGraphInclusion τ * s.map (starRingEnd ℂ) * periodGraphQuotient τ) * periodGraphInclusion τ =
      (periodGraphQuotient τ * periodGraphInclusion τ) * s.map (starRingEnd ℂ) * (periodGraphQuotient τ * periodGraphInclusion τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, quotient_mul_inclusion_eq_zero, quotient_mul_inclusion_frob, quotient_frob_mul_inclusion]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem J_mul_residue {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (s : CoordinateFamily g) : toC (hcLe2 τ) * residue_partition_sum_mem τ s = (-I) • residue_partition_sum_mem τ s := by
  simp only [residue_partition_sum_mem, ← Matrix.mul_assoc, J_mul_inclusion_frob h, Matrix.smul_mul]

theorem residue_mul_J {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (s : CoordinateFamily g) : residue_partition_sum_mem τ s * toC (hcLe2 τ) = I • residue_partition_sum_mem τ s := by
  simp only [residue_partition_sum_mem, Matrix.mul_assoc, quotient_frob_mul_J h, Matrix.mul_smul]

theorem residue_add7 (τ s t : CoordinateFamily g) : residue_partition_sum_mem τ (s + t) = residue_partition_sum_mem τ s + residue_partition_sum_mem τ t := by
  simp only [residue_partition_sum_mem, Matrix.mul_add, Matrix.add_mul]

theorem residue_smul (τ s : CoordinateFamily g) (c : ℂ) : residue_partition_sum_mem τ (c • s) = c • residue_partition_sum_mem τ s := by
  simp only [residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]

end Siegel2.ComplexStructureMatrixIdentities
