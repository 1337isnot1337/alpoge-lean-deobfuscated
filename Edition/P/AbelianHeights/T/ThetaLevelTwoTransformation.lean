/- Reading edition
Shows integer characteristics leave theta functions unchanged, extracts evenness of
off-diagonal blocks for level two symplectic matrices, and derives nonzero scalar theta
transformation laws from level inputs.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierSquareStatements
public import P.AbelianHeights.S.SymplecticThetaScalarTransformation
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
public import P.AbelianHeights.F.FourierExpansionAndThetaSpanning
public import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma half_even_int_cast_eq {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = intVecToComplex2 (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [intVecToComplex2, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma theta_integer_char_eq_zero_char (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : thetaWithComplexCharacteristic τ (intVecToComplex2 u) (intVecToComplex2 v) z = thetaWithComplexCharacteristic τ 0 0 z := by
  have h1 := theta_add_int_alpha τ 0 (intVecToComplex2 v) z u
  have h2 := theta_add_int_beta τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma two_dvd_lower_left_block {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma two_dvd_upper_right_block {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma congruent_of_mul_level {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity (n * m) γ) : IsCongruentToIdentity m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem exists_nonzero_theta_scalar {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : IsCongruentToIdentity 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : ∃ s : ℂ, s ≠ 0 ∧ isThetaMultiplier γ τ s := by
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_symplectic_theta_scalar symplectic_action_well_defined
    theta_functions_spanned_by_basis theta_not_identically_zero hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (two_dvd_lower_left_block h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (two_dvd_upper_right_block h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      intVecToComplex2 (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := half_even_int_cast_eq hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      intVecToComplex2 (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := half_even_int_cast_eq hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, theta_integer_char_eq_zero_char] at hz
  exact hz

theorem theta_square_transform_of_level (hF : thetaMultiplierSquareLaw) :
    thetaSquareTransformation := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : IsCongruentToIdentity K γ := congruent_of_mul_level hcong
  have h2 : IsCongruentToIdentity 2 γ := congruent_of_mul_level (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegelDenominator γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : thetaWithComplexCharacteristic (siegelAction γ τ) 0 0 ((siegelDenominator γ τ)⁻¹ᵀ *ᵥ z) =
      s * thetaWithComplexCharacteristic τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hExpSq : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, hExpSq]
  ring

theorem level_transform_from_inputs : multiplierSquareReduction := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : IsCongruentToIdentity K γ := congruent_of_mul_level hcong
  have h2 : IsCongruentToIdentity 2 γ := congruent_of_mul_level (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, hTau0Mem, s₀, hs₀, hTau0Spec⟩ := hV' γ hγ hK'
  have hDetNe : (siegelDenominator γ τ₀).det ≠ 0 :=
    (symplectic_action_well_defined g γ hγ τ₀ hTau0Mem).1.ne_zero
  have hc₀ := hc τ₀ hTau0Mem s₀ hs₀
  rw [hTau0Spec] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (siegelDenominator γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hDetNe)
  rw [hc τ hτ s hs, hc1, one_mul]

end ArithmeticCore.AbelianHeights2
