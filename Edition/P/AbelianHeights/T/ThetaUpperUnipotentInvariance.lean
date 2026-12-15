/- Reading edition
Shows that upper unipotent symplectic matrices with even symmetric block act by
translation, have trivial automorphy factor, and leave the theta function unchanged,
giving their transformation law.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma upper_unipotent_map_cast (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma upper_unipotent_automorphy_factor (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegelDenominator (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [siegelDenominator, upper_unipotent_map_cast, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma upper_unipotent_action (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [siegelAction, upper_unipotent_automorphy_factor, upper_unipotent_map_cast]
  simp

private lemma quadratic_form_cast (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVecToComplex2 n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ intVecToComplex2 n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [intVecToComplex2, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma theta_invariant_even_shift (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    thetaWithComplexCharacteristic (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = thetaWithComplexCharacteristic τ 0 0 z := by
  unfold thetaWithComplexCharacteristic
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : intVecToComplex2 n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ intVecToComplex2 n =
      intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      quadratic_form_cast, nsmul_eq_mul]
    push_cast
    ring
  have hExpOne : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), hExpOne, mul_one]

private lemma source_siegel_i_smul_one : sourceSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem upper_unipotent_theta_transform : upperTranslationMultiplier := by
  intro g B _
  refine ⟨I • 1, source_siegel_i_smul_one, 1, ?_, ?_⟩
  · intro z
    rw [upper_unipotent_action, upper_unipotent_automorphy_factor, upper_unipotent_map_cast, theta_invariant_even_shift]
    simp
  · rw [upper_unipotent_automorphy_factor]
    simp

end ArithmeticCore.AbelianHeights2
