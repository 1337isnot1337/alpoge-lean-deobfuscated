/- Reading edition
Combines action, reduction, Jacobian and step-error inputs with symplectic identities to
establish a positive congruence level bound statement for every genus.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix FaltingsHeightBounds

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
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
  congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem congruence_level_bound_assembly : FrameLevelFromThreshold := by
  intro c M₁ hact hReductionBound hSecond hThird g
  obtain ⟨hc, hτ⟩ := hReductionBound g
  refine ⟨by positivity, ?_⟩
  intro M hM hdvd τ hTau
  simp only at hdvd
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ g (c g) ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left (M₁ g (c g)) 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ hTau
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ hTau
  obtain ⟨f, hf⟩ := hSecond g (c g) hc M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have hStepErrorAtGamma := hThird g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplectic_inv_mul_self, siegel_action_one] at hStepErrorAtGamma

end ArithmeticCore.AbelianHeights2
