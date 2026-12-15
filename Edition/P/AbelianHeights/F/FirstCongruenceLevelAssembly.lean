/- Reading edition
Combines reduction, Jacobian and step-error inputs with symplectic action identities to
produce the first congruence level statement for theta transformations.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

private theorem siegel_action_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have hOneTopLeft : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have hOneBottomRight : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [symplecticAction2, symplecticNumerator, symplecticDenominator, hOneTopLeft, h12, h21, hOneBottomRight]

private theorem symplectic_inv_mul_self {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem first_level_from_reduction_inputs : frameNonvanishingReduction := by
  intro hact hReductionBound hJac hStepError g
  obtain ⟨c, hc, hτ⟩ := hReductionBound g
  obtain ⟨M₁, hM₁⟩ := hJac g c hc
  refine ⟨2 * max M₁ 1, by positivity, ?_⟩
  intro M hM hdvd τ hTau
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left M₁ 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ hTau
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ hTau
  obtain ⟨f, hf⟩ := hM₁ M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have hStepErrorAtGamma := hStepError g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplectic_inv_mul_self, siegel_action_one] at hStepErrorAtGamma

end ArithmeticCore.AbelianHeights2
