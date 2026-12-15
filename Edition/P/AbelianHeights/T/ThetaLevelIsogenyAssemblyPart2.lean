/- Reading edition
Combines lifting, injectivity, bounding and isogeny hypotheses to assemble a level-wise
statement relating theta constants at two period matrices with congruence and divisibility
conditions.
-/

module
public import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Matrix

theorem theta_level_isogeny_assembly : ThetaConstantsModulusReduction := by
  intro hB hE hCond hInj hBound g
  obtain ⟨K, hK, hKSpec⟩ := hE g
  refine ⟨K, hK, fun M hM hMProp τ τ' hτ hτ' hProp => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hMProp
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hMProp
  have hBPair := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hProp
  obtain ⟨R, b, hF'⟩ := hCond g τ τ' hτ hτ' (hKSpec M hM hKM τ τ' hτ hτ' hBPair)
  have hTranslate : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaledPeriodVector τ M p q + b =
      scaledPeriodVector τ' M p q + ((2 : ℕ) : ℂ) • periodVector2 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaledPeriodVector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := hBPair p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hBound g M τ τ' R b hM h2 hτ hτ' hF' hTranslate

end ArithmeticCore.AbelianHeights2
