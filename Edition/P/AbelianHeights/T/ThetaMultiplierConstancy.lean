/- Reading edition
Shows that a multiplier relating proportional theta constant vectors is constant on
equivalence classes, and assembles a statement about modular theta multipliers at
congruent levels.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private lemma multiplier_const_of_proportional {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : ThetaCharacteristic g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (hRel : ∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', ThetaCharacteristicCongruent M N c c' ∧ thetaConstant M τ c' ≠ 0)
    (hEvalEq6 : ∀ c, thetaConstant M τ' c = κ * ε c * thetaConstant M τ c)
    (hProp : thetaConstant M τ' = lam • thetaConstant M τ) (c : ThetaCharacteristic g M) :
    ε c = lam / κ := by
  obtain ⟨c', hcPrimeMem, hcPrimeNe⟩ := hnz c
  have h1 := hEvalEq6 c'
  rw [hProp, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ hcPrimeNe h1
  rw [hRel c c' hcPrimeMem, h2, mul_div_cancel_left₀ _ hκ]

theorem theta_multiplier_assembly : levelCongruenceOfInputs := by
  intro hEvalEq6 hnz g N hN
  obtain ⟨K, hK, hKM⟩ := hEvalEq6 g N hN
  refine ⟨K, hK, fun M hM hMCong hMCond γ τ hγ hcong hτ hProp => ?_⟩
  obtain ⟨ε, -, hRel, hκ⟩ := hKM M hM hMCong hMCond γ hγ hcong
  obtain ⟨lam, hLamPos, hLamSpec2⟩ := hProp
  obtain ⟨κ, hKappaPos, hKappaSpec⟩ := hκ τ hτ
  have hEpsEq : ∀ c, ε c = lam / κ := multiplier_const_of_proportional hKappaPos hRel
    (fun c => hnz g N M τ c hN hM hMCond hτ) hKappaSpec hLamSpec2
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨mu3, hMuNe, hMuSpec8⟩ := hκ σ hσ
  refine ⟨mu3 * (lam / κ), mul_ne_zero hMuNe (div_ne_zero hLamPos hKappaPos), ?_⟩
  funext c
  rw [hMuSpec8 c, hEpsEq c, Pi.smul_apply, smul_eq_mul]

end ArithmeticCore.AbelianHeights2
