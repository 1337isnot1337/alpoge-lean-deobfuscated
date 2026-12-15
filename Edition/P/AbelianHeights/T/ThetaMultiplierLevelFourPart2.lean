/- Reading edition
For symplectic matrices congruent to the identity modulo 4, shows the theta multiplier
squares to the automorphy determinant and deduces the corresponding transformation
statement.
-/

module

public import P.AbelianHeights.T.ThetaTransformationMultiplierStatementsPart2
import P.AbelianHeights.T.ThetaLevelTwoTransformation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma congruent_two_of_congruent_four {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : IsCongruentToIdentity 4 γ) : IsCongruentToIdentity 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma sq_multiplier_eq_det (hC : thetaMultiplierSquareUpToConstant) (hV : existsSquareRootFactor)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : IsCongruentToIdentity 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {s : ℂ}
    (hs : isThetaMultiplier γ τ s) : s ^ 2 = (siegelDenominator γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (congruent_two_of_congruent_four h4)
  obtain ⟨τ₀, hTau0Pos, s₀, hs₀, hS0Prop⟩ := hV g γ hγ h4
  have hDetNe : (siegelDenominator γ τ₀).det ≠ 0 :=
    (symplectic_action_well_defined g γ hγ τ₀ hTau0Pos).1.ne_zero
  have hc₀ := hc τ₀ hTau0Pos s₀ hs₀
  rw [hS0Prop] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (siegelDenominator γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hDetNe)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem theta_multiplier_level_four : thetaNullSquareFromInputs := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ (congruent_two_of_congruent_four h4) hτ
  have hsq := sq_multiplier_eq_det hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegelDenominator γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : thetaWithComplexCharacteristic (siegelAction γ τ) 0 0 ((siegelDenominator γ τ)⁻¹ᵀ *ᵥ z) =
      s * thetaWithComplexCharacteristic τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hExpSq : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, hExpSq]
  ring

end ArithmeticCore.AbelianHeights2
