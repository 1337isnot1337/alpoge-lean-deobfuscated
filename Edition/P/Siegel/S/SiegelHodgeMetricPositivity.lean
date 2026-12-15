/- Reading edition
Manipulates period-graph matrices attached to points of Siegel space, including
conjugation, symplectic J-identities and cancellation. These identities show that a
corrected Hodge metric remains positive definite for perturbations in an admissible
neighbourhood.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureMatrixIdentities

noncomputable section
namespace Siegel2.HodgeMetricPositivity
open Matrix Complex Siegel2.ComplexStructureMatrixIdentities
open scoped ComplexOrder
variable {g : ℕ}

theorem map_ofReal_mul6 (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_neg2 (A : MatrixFamily g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem period_graph_frobenius_conj_transpose (τ : CoordinateFamily g) : (periodGraphQuotient (conjugateTauMatrix τ))ᴴ = (periodGraphQuotient τ)ᵀ := by
  have h := quotient_conj (conjugateTauMatrix τ)
  rw [frobeniusLift_involutive] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem J_mul_inclusion_eq_neg_transpose {τ : CoordinateFamily g} (hτ : τ.IsSymm) : J (Fin g) ℂ * periodGraphInclusion τ = -(periodGraphQuotient τ)ᵀ := by
  simp [Matrix.J, periodGraphInclusion, periodGraphQuotient, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem eq_of_mul_inclusions_eq {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {X X' : MatrixFamily g ℂ}
    (h₁ : X * periodGraphInclusion τ = X' * periodGraphInclusion τ) (h₂ : X * periodGraphInclusion (conjugateTauMatrix τ) = X' * periodGraphInclusion (conjugateTauMatrix τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : MatrixFamily g ℂ, (2 * I) • Z = Z * periodGraphInclusion τ * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient (conjugateTauMatrix τ) -
      Z * periodGraphInclusion (conjugateTauMatrix τ) * ((τ.map im)⁻¹).map ofReal * periodGraphQuotient τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have hTwoINeZero : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ hTwoINeZero
  simp only [key, h₁, h₂]


theorem hodge_metric_slice_mul_inclusion {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) (s : CoordinateFamily g) :
    toC (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) * periodGraphInclusion τ₀ =
      (I • (periodGraphQuotient τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (realSliceMatrix τ₀ s) = periodGraphInclusion (conjugateTauMatrix τ₀) * s * periodGraphQuotient (conjugateTauMatrix τ₀) +
      periodGraphInclusion τ₀ * s.map (starRingEnd ℂ) * periodGraphQuotient τ₀ := by
    rw [toC_realSlice_eq_add_conj, residue_conj_eq]
    rfl
  have hTransformEq5 : toC (realSliceMatrix τ₀ s) * periodGraphInclusion τ₀ =
      periodGraphInclusion (conjugateTauMatrix τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (periodGraphInclusion τ₀ * _), quotient_mul_inclusion_eq_zero, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (periodGraphInclusion (conjugateTauMatrix τ₀) * s), quotient_frob_mul_inclusion]
  have hLeftMulEq : toC (realSliceMatrix τ₀ s) * periodGraphInclusion (conjugateTauMatrix τ₀) =
      periodGraphInclusion τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (periodGraphInclusion (conjugateTauMatrix τ₀) * s), quotient_mul_inclusion_eq_zero, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (periodGraphInclusion τ₀ * _), quotient_mul_inclusion_frob]
  have hSqMulEq : toC (realSliceMatrix τ₀ s) * toC (realSliceMatrix τ₀ s) * periodGraphInclusion τ₀ = periodGraphInclusion τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, hTransformEq5, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeftMulEq]
    simp only [Matrix.mul_assoc]
  have hq : toC (extendModuli τ₀) = -(J (Fin g) ℂ * toC (hcLe2 τ₀)) := by
    rw [extendModuli, toC_neg2, to_complex_mul, toC_J]
  rw [to_complex_mul, toC_sub2, toC_one, to_complex_mul, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hSqMulEq,
    ← Matrix.mul_one (periodGraphInclusion τ₀), Matrix.mul_assoc (periodGraphInclusion τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, J_mul_inclusion_eq_I_smul h, Matrix.mul_smul, J_mul_inclusion_eq_neg_transpose h.1]
  simp

theorem double_symm_mul_inclusion_eq (τ₀ D : CoordinateFamily g) :
    ((2 : ℂ) • ((periodGraphQuotient (conjugateTauMatrix τ₀))ᴴ * D * periodGraphQuotient (conjugateTauMatrix τ₀) + ((periodGraphQuotient (conjugateTauMatrix τ₀))ᴴ * D * periodGraphQuotient (conjugateTauMatrix τ₀))ᵀ)) * periodGraphInclusion τ₀ =
      (2 : ℂ) • ((periodGraphQuotient τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, period_graph_frobenius_conj_transpose, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (periodGraphQuotient (conjugateTauMatrix τ₀)), quotient_frob_mul_inclusion,
    Matrix.mul_assoc ((periodGraphQuotient (conjugateTauMatrix τ₀))ᵀ), Matrix.mul_assoc Dᵀ, quotient_mul_inclusion_eq_zero, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem imag_rescale_identity (W y t s : CoordinateFamily g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem hodge_metric_correction_posDef {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) {s : CoordinateFamily g} (hs : s ∈ additional_joint_input_proof τ₀) :
    (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : CoordinateFamily g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with hDDef
  set H : MatrixFamily g ℂ := (periodGraphQuotient (conjugateTauMatrix τ₀))ᴴ * D * periodGraphQuotient (conjugateTauMatrix τ₀) with hH
  have hImInvMul : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← map_ofReal_mul6, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have hSConjTrans : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have hSumTransEq : toC (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) * periodGraphInclusion τ₀ = ((2 : ℂ) • (H + Hᵀ)) * periodGraphInclusion τ₀ := by
    rw [hodge_metric_slice_mul_inclusion h, hH, double_symm_mul_inclusion_eq, hDDef, hSConjTrans, Matrix.smul_mul, Matrix.mul_assoc (periodGraphQuotient τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, imag_rescale_identity _ _ _ _ hImInvMul]
  have hDConjEqTrans : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hHConjEqTrans : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((periodGraphQuotient (conjugateTauMatrix τ₀))ᴴ).map (starRingEnd ℂ) = (periodGraphQuotient (conjugateTauMatrix τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := quotient_conj (conjugateTauMatrix τ₀)
    rw [frobeniusLift_involutive] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, hDConjEqTrans, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      period_graph_frobenius_conj_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have hHTransConjEq : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, hHConjEqTrans, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun hHConjEqTrans i) j
    have b := congrFun (congrFun hHTransConjEq i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) * periodGraphInclusion (conjugateTauMatrix τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * periodGraphInclusion (conjugateTauMatrix τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) hSumTransEq
    simp only [Matrix.map_mul] at this
    rwa [toC_conj, inclusion_conj, hFc] at this
  have hE := eq_of_mul_inclusions_eq h hSumTransEq hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply toC_injective2
    rw [toC_transpose2, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set xc : SymplecticIndex g → ℂ := fun i => (x i : ℂ) with hxc
    have hStarXc : star xc = xc := by
      funext i
      simp [xc]
    have e1 : ((star x ⬝ᵥ (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        xc ⬝ᵥ (toC (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) *ᵥ xc) := by
      simp [xc, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have hQuadFormEq : xc ⬝ᵥ (H *ᵥ xc) = star (periodGraphQuotient (conjugateTauMatrix τ₀) *ᵥ xc) ⬝ᵥ (D *ᵥ (periodGraphQuotient (conjugateTauMatrix τ₀) *ᵥ xc)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, hStarXc]
    have e2 : xc ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ xc) =
        4 * (star (periodGraphQuotient (conjugateTauMatrix τ₀) *ᵥ xc) ⬝ᵥ (D *ᵥ (periodGraphQuotient (conjugateTauMatrix τ₀) *ᵥ xc))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec xc Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ xc), hQuadFormEq,
        smul_eq_mul]
      ring
    have hu : periodGraphQuotient (conjugateTauMatrix τ₀) *ᵥ xc ≠ 0 := by
      intro hu0
      have hconj : periodGraphQuotient τ₀ *ᵥ xc = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (periodGraphQuotient (conjugateTauMatrix τ₀)) xc i
        have hL' := quotient_conj (conjugateTauMatrix τ₀)
        rw [frobeniusLift_involutive] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ xc = xc := hStarXc
        rw [hx'] at this
        simpa using this.symm
      have hSplit := split h
      have h0 : ((2 * I) • (1 : MatrixFamily g ℂ)) *ᵥ xc = 0 := by
        rw [← hSplit, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec xc _ (periodGraphQuotient τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have hXcEqZero : xc = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun hXcEqZero i
      simpa [xc] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (extendModuli τ₀ * (1 - realSliceMatrix τ₀ s * realSliceMatrix τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end Siegel2.HodgeMetricPositivity
