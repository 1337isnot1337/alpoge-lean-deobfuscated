/- Reading edition
Reindexes the integer lattice by a unimodular transpose to prove theta invariance and
obtain the multiplier square identity for the associated block diagonal transformation.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private abbrev intMatrixToComplex (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma intMatrixToComplex_mul_inv (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    intMatrixToComplex U * intMatrixToComplex U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def transposeMulVecEquiv2 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma intVecToComplex_transpose_mulVec (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVecToComplex2 (Uᵀ *ᵥ n) = (intMatrixToComplex U)ᵀ *ᵥ intVecToComplex2 n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma theta_zero_char_unimodular (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    thetaWithComplexCharacteristic (intMatrixToComplex U * τ * (intMatrixToComplex U)ᵀ) 0 0 (intMatrixToComplex U *ᵥ z) =
      thetaWithComplexCharacteristic τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ intMatrixToComplex U *ᵥ w = ((intMatrixToComplex U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold thetaWithComplexCharacteristic
  simp only [add_zero]
  rw [← (transposeMulVecEquiv2 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (intVecToComplex2 m ⬝ᵥ τ *ᵥ intVecToComplex2 m) +
      2 * Real.pi * I * (intVecToComplex2 m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [transposeMulVecEquiv2, Equiv.coe_fn_mk, intVecToComplex_transpose_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem block_diagonal_theta_multiplier_sq : diagonalUnitMultiplier := by
  intro g U hU _
  have hinv := intMatrixToComplex_mul_inv U hU
  have hCastFromBlocks : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (intMatrixToComplex U) 0 0 (intMatrixToComplex U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [intMatrixToComplex, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      siegelDenominator (fromBlocks U 0 0 U⁻¹ᵀ) τ = (intMatrixToComplex U⁻¹)ᵀ := by
    intro τ
    simp [siegelDenominator, hCastFromBlocks]
  have hInvTranspose : ((intMatrixToComplex U⁻¹)ᵀ)⁻¹ = (intMatrixToComplex U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have hBlockAction : siegelAction (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        intMatrixToComplex U * ((I : ℂ) • 1) * (intMatrixToComplex U)ᵀ := by
      simp only [siegelAction, hCastFromBlocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, hInvTranspose]
    rw [hBlockAction, hdenom, hInvTranspose, transpose_transpose, hCastFromBlocks, toBlocks_fromBlocks₂₁,
      theta_zero_char_unimodular U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [intMatrixToComplex, Int.cast_det] using h.symm

end ArithmeticCore.AbelianHeights2
