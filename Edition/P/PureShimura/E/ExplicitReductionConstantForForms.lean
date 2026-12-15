/- Reading edition
Restates the existence of a positive reduction constant for positive definite real
quadratic forms under integral change of basis as an explicitly bounded uniform statement.
-/

import P.PureShimura.I.IntegralReductionOfQuadraticForms
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.R
open Matrix Siegel2
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem explicit_reduction_constant_exists (red : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (routing_lower_bound : GramDeterminantBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Lower fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), LaurentPoly c ((intMatrixToReal2 P.1)ᵀ * Q * intMatrixToReal2 P.1) χ := by
  refine (red n).imp_of_const fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := GaloisActionOnDomainPoints.posDef_quadratic_lower_bound hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have hScaledQ := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ siegelProof n :=
    ⟨((show (t • Q).IsSymm from hScaledQ.1).map _).smul _, im.symm ▸ hScaledQ⟩
  obtain ⟨γ, ⟨hGammaMem, hOrth⟩, r1, r2, hImageEq, -⟩ := H _ hτ
  have x := (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((Siegel2.act2 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := hOrth.1
  generalize Siegel2.act2 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show GaloisActionOnDomainPoints.realSquareMatrix (fromBlocks A B C D) = fromBlocks (intMatrixToReal2 A) (intMatrixToReal2 B) (intMatrixToReal2 C) (intMatrixToReal2 D) from fromBlocks_map _ _ _ _ _,
    hcLe2, hcLe2, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at hImageEq
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have hDetUnit := hOrth.det_pos.ne'.isUnit
  have s1 : intMatrixToReal2 B * (intMatrixToReal2 C)ᵀ + -(intMatrixToReal2 A * (intMatrixToReal2 D)ᵀ) = -1 := by
    have := congrArg GaloisActionOnDomainPoints.realSquareMatrix sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : intMatrixToReal2 D * (intMatrixToReal2 C)ᵀ + -(intMatrixToReal2 C * (intMatrixToReal2 D)ᵀ) = 0 := by
    have := congrArg GaloisActionOnDomainPoints.realSquareMatrix sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : intMatrixToReal2 D * (t • Q)⁻¹ * (intMatrixToReal2 D)ᵀ + intMatrixToReal2 C * (t • Q) * (intMatrixToReal2 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (intMatrixToReal2 D)ᵀ - x.2.2.2 * (intMatrixToReal2 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ intMatrixToReal2 C i j ^ 2 := by
      simpa [intMatrixToReal2] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => intMatrixToReal2 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (intMatrixToReal2 C i))
    have a3 : 0 ≤ (intMatrixToReal2 D * (t • Q)⁻¹ * (intMatrixToReal2 D)ᵀ) i i := (hScaledQ.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have hScaledDiagEq : (intMatrixToReal2 C * (t • Q) * (intMatrixToReal2 C)ᵀ) i i = t * (intMatrixToReal2 C i ⬝ᵥ Q *ᵥ intMatrixToReal2 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have hDiagEq := congrFun (congrFun S i) i
    have hInvColumnEstimate := hImageEq (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ hDetUnit, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at hInvColumnEstimate
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans hInvColumnEstimate
    rw [Matrix.add_apply, hScaledDiagEq] at hDiagEq
    have hInvDiagLower : t * l ≤ Y⁻¹ i i := by nlinarith
    have hScaledDiagBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left hInvDiagLower (mul_nonneg (sq_nonneg c) (this.le.trans hInvDiagLower))]
  have z : intMatrixToReal2 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have hDMulTransposeA : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have hMapDMulTransposeA : intMatrixToReal2 D * (intMatrixToReal2 A)ᵀ = 1 := (intCastMatrix_mul D Aᵀ).symm.trans (hDMulTransposeA ▸ map_one GaloisActionOnDomainPoints.realSquareMatrix)
  have y : intMatrixToReal2 A * Q * (intMatrixToReal2 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (intMatrixToReal2 A) hDetUnit]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ hScaledQ.det_pos.ne'.isUnit, mul_assoc, hMapDMulTransposeA, mul_one]
  have hInvTPos := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 hDMulTransposeA, hDMulTransposeA⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos hInvTPos (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hInvTPos, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) hInvTPos.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hImageEq m) hInvTPos.le
end PureShimura2.R
