/- Reading edition
Relates period matrices along a real slice through a Siegel point via the period graph
inclusion and quotient, showing the chosen witness matrix transforms by conjugation under
slice moves.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.C.ComplexStructureMatrixIdentities

noncomputable section
namespace Siegel2.SliceTransport
open Matrix Complex
variable {g : ℕ}

private theorem graph_quotient_mul_inclusion (τ : CoordinateFamily g) : periodGraphQuotient (conjugateTauMatrix τ) * periodGraphInclusion τ = τ - conjugateTauMatrix τ := by
  simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem imag_difference_inv_mul_self {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : (τ - conjugateTauMatrix τ)⁻¹ * (τ - conjugateTauMatrix τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have hImMulInv : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - conjugateTauMatrix τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← graph_quotient_mul_inclusion, ComplexStructureMatrixIdentities.quotient_frob_mul_inclusion, Matrix.smul_mul, Matrix.mul_smul, hImMulInv, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem slice_matrix_mul_inclusion (τ₀ s : CoordinateFamily g) :
    toC (realSliceMatrix τ₀ s) * periodGraphInclusion τ₀ = periodGraphInclusion (conjugateTauMatrix τ₀) * (s * (τ₀ - conjugateTauMatrix τ₀)) := by
  rw [ComplexStructureMatrixIdentities.toC_realSlice_eq_add_conj, Matrix.add_mul, ComplexStructureMatrixIdentities.residue_conj_eq]
  simp only [residue_partition_sum_mem, Matrix.mul_assoc, ComplexStructureMatrixIdentities.quotient_mul_inclusion_eq_zero, Matrix.mul_zero, add_zero, graph_quotient_mul_inclusion]

private theorem one_add_slice_mul_inclusion {τ₀ s : CoordinateFamily g} (h : τ₀ ∈ siegelProof g)
    (hd : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + realSliceMatrix τ₀ s) * periodGraphInclusion τ₀ = periodGraphInclusion (sliceToPoint τ₀ s) * (1 + s * (τ₀ - conjugateTauMatrix τ₀)) := by
  have h1 := imag_difference_inv_mul_self h
  have h2 : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ * ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - conjugateTauMatrix τ₀)) = τ₀ - conjugateTauMatrix τ₀ := by
    have : 1 + s * (τ₀ - conjugateTauMatrix τ₀) = ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) * (τ₀ - conjugateTauMatrix τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : sliceToPoint τ₀ s * (1 + s * (τ₀ - conjugateTauMatrix τ₀)) = τ₀ + conjugateTauMatrix τ₀ * (s * (τ₀ - conjugateTauMatrix τ₀)) := by
    rw [sliceToPoint, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [ComplexStructureMatrixIdentities.toC_add2, ComplexStructureMatrixIdentities.toC_one, Matrix.add_mul, Matrix.one_mul, slice_matrix_mul_inclusion]
  simp only [periodGraphInclusion, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem witness_slice_conjugation {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) {s : CoordinateFamily g} (hs : s ∈ additional_joint_input_proof τ₀) :
    hcLe2 (sliceToPoint τ₀ s) * (1 + realSliceMatrix τ₀ s) = (1 + realSliceMatrix τ₀ s) * hcLe2 τ₀ := by
  obtain ⟨hu, -, hd⟩ := (cayley_chart_properties g τ₀ h).2.1 s hs
  have key := one_add_slice_mul_inclusion h hd
  apply ComplexStructureMatrixIdentities.real_eq_of_mul_inclusion_eq h
  have lhs : toC (hcLe2 (sliceToPoint τ₀ s) * (1 + realSliceMatrix τ₀ s)) * periodGraphInclusion τ₀ =
      I • (periodGraphInclusion (sliceToPoint τ₀ s) * (1 + s * (τ₀ - conjugateTauMatrix τ₀))) := by
    rw [ComplexStructureMatrixIdentities.to_complex_mul, Matrix.mul_assoc, key, ← Matrix.mul_assoc, ComplexStructureMatrixIdentities.J_mul_inclusion_eq_I_smul hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + realSliceMatrix τ₀ s) * hcLe2 τ₀) * periodGraphInclusion τ₀ =
      I • (periodGraphInclusion (sliceToPoint τ₀ s) * (1 + s * (τ₀ - conjugateTauMatrix τ₀))) := by
    rw [ComplexStructureMatrixIdentities.to_complex_mul, Matrix.mul_assoc, ComplexStructureMatrixIdentities.J_mul_inclusion_eq_I_smul h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end Siegel2.SliceTransport
