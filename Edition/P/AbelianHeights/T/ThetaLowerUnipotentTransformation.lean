/- Reading edition
Proves the theta transformation law for lower unipotent symplectic matrices with even
symmetric block, combining Siegel space stability, inversion, and a nonvanishing theta
value at i times the identity.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierGeneratorReduction
public import P.AbelianHeights.T.ThetaLevelTwoTransformation
public import P.AbelianHeights.T.ThetaAnalysisAndWeightedRelations
public import P.AbelianHeights.T.ThetaFourierExpansionsAlgebraic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem siegel_add_integer_symmetric {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : sourceSiegel (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem siegel_det_unit_and_neg_inv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    IsUnit τ.det ∧ sourceSiegel (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    symplectic_action_well_defined g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : symplecticDenominator (J (Fin g) ℤ) τ = τ := by
    simp [symplecticDenominator, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : symplecticAction2 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [symplecticAction2, hd]
    simp [symplecticNumerator, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem inv_neg_eq_neg_inv2 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem theta_char_zero_eq_theta (τ : Matrix (Fin g) (Fin g) ℂ) :
    thetaRealCharacteristic τ 0 0 = thetaWithComplexCharacteristic τ 0 0 0 := by
  unfold thetaRealCharacteristic thetaWithComplexCharacteristic
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have hShiftEq : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = intVecToComplex2 n + 0 := by
    funext j
    simp [intVecToComplex2]
  rw [h0, hShiftEq]
  simp

private theorem theta_lower_unipotent_transform_aux {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (hDetOne5 : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      thetaRealCharacteristic (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * thetaRealCharacteristic τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with hCEq
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := theta_characteristic_identities g
  set complexMatrix : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with hMapEq48
  obtain ⟨hu, h₁⟩ := siegel_det_unit_and_neg_inv hτ
  have h₂ := siegel_add_integer_symmetric h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -complexMatrix := by
    ext i j
    simp [complexMatrix]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + complexMatrix = (complexMatrix * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -complexMatrix = -((complexMatrix * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((complexMatrix * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact hDetOne5.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -complexMatrix)⁻¹ = τ * (complexMatrix * τ + 1)⁻¹ := by
    rw [hτ₂, inv_neg_eq_neg_inv2 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := theta_inversion_formula g τ hτ
  obtain ⟨k₂, hk₂, hkSpec⟩ := theta_inversion_formula g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (complexMatrix * τ + 1).det) * hI + (complexMatrix * τ + 1).det * hd
  · have ht := theta_integral_translation g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, hkSpec, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem theta_at_i_identity_ne_zero :
    thetaWithComplexCharacteristic (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have hExpEq : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((intVecToComplex2 n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (intVecToComplex2 n + 0)) + 2 * Real.pi * I * ((intVecToComplex2 n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [intVecToComplex2, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have hSumBound := SiegelFourier.summable_pi_prod4 (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => SiegelFourier.summable_gaussian_shift2 Real.pi_pos 0
    refine hSumBound.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : thetaWithComplexCharacteristic (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold thetaWithComplexCharacteristic
    exact tsum_congr hExpEq
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem sourceSiegel_I_smul_one2 : sourceSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem lower_unipotent_mem_symplectic {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem lower_unipotent_congruent_mod_two (B : Matrix (Fin g) (Fin g) ℤ) :
    IsCongruentToIdentity 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem lower_unipotent_theta_transform : lowerTranslationMultiplier := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with hGammaDef2
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := lower_unipotent_mem_symplectic hB
  have h2 : IsCongruentToIdentity 2 γ := lower_unipotent_congruent_mod_two B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with hTauDef2
  have hτ : sourceSiegel τ := sourceSiegel_I_smul_one2
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : siegelDenominator γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [siegelDenominator, γ, fromBlocks_map]
  have hact : siegelAction γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [siegelAction, hden]
    simp [γ, fromBlocks_map]
  have hDetOne5 : IsUnit (siegelDenominator γ τ).det := (symplectic_action_well_defined g γ hγ τ hτ).1
  rw [hden] at hDetOne5
  obtain ⟨κ, hκ, hθ⟩ := theta_lower_unipotent_transform_aux hτ hB hDetOne5
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← theta_char_zero_eq_theta, hθ, theta_char_zero_eq_theta] at h0
  have hThetaNe : thetaWithComplexCharacteristic τ 0 0 0 ≠ 0 := theta_at_i_identity_ne_zero
  have hsEq : s = κ := (mul_right_cancel₀ hThetaNe h0).symm
  rw [hden, hsEq, hκ]

end ArithmeticCore.AbelianHeights2
