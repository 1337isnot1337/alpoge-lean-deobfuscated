/- Reading edition
Combines lower block multiplication formulas and a quadratic form change of variables to
prove that admissible transformation factors multiply under successive symplectic actions.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierSquareStatements
public import P.AbelianHeights.S.SymplecticThetaScalarTransformation
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma complex_mul_to_blocks_bottom_left (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma complex_mul_to_blocks_bottom_right (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_map_int_cast_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma quadratic_form_congruence (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem transformation_factor_mul : thetaMultiplierCocycle := by
  intro g γ₁ γ₂ hGammaLeft hGammaRight τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨hTauTwo, -, hP₂, -⟩ := symplectic_inv_transpose_identities symplectic_action_well_defined hGammaRight hτ
  obtain ⟨hDetTwo, -, hBlockEq⟩ := symplectic_action_well_defined g γ₂ hGammaRight τ hτ
  obtain ⟨hDetOne4, -, -⟩ := symplectic_action_well_defined g γ₁ hGammaLeft _ hTauTwo
  have hact : siegelAction (γ₁ * γ₂) τ = siegelAction γ₁ (siegelAction γ₂ τ) := hBlockEq γ₁ hGammaLeft
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := siegelAction γ₂ τ with hτ₂
  set Q₂ := siegelDenominator γ₂ τ with hQ₂
  set Q₁ := siegelDenominator γ₁ τ₂ with hQ₁
  have hQTwoUnit : IsUnit Q₂.det := hDetTwo
  have hQOneUnit : IsUnit Q₁.det := hDetOne4
  have hQInvTranspose : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have hMapMul : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := matrix_map_int_cast_mul γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [hMapMul, complex_mul_to_blocks_bottom_left]
  have hQ : siegelDenominator (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, siegelAction, Matrix.mul_assoc, nonsing_inv_mul _ hQTwoUnit, Matrix.mul_one]
    have hQOneEq2 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have hQ2Eq : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [siegelDenominator, hMapMul, complex_mul_to_blocks_bottom_left, complex_mul_to_blocks_bottom_right, hQOneEq2, h2, h1, hQ2Eq]
    noncomm_ring
  have hP : (siegelDenominator (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have hLowerBlock : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have hQOneEq2 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, hQInvTranspose, hQOneEq2]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQOneUnit, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegelDenominator (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [hLowerBlock, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (siegelDenominator (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, quadratic_form_congruence]
  have e1 : thetaWithComplexCharacteristic (siegelAction γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * thetaWithComplexCharacteristic τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : thetaWithComplexCharacteristic τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * thetaWithComplexCharacteristic τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end ArithmeticCore.AbelianHeights2
