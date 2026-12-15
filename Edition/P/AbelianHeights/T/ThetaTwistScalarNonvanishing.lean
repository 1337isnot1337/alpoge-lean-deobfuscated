/- Reading edition
Proves that a scalar relating twisted, permuted theta constants to a vector is nonzero,
because a positive lower bound on the theta sup norm forbids all theta constants
vanishing.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private lemma theta_eq_zero_of_scaled_perm_zero {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M} {ε : ThetaCharacteristic g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * thetaConstant M τ (σ c) = 0) (c : ThetaCharacteristic g M) :
    thetaConstant M τ c = 0 := by
  have hEpsNe : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hEpsNe

theorem twist_scalar_nonzero : twistScalarNonzero := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb hBound hκ
  subst hκ
  have h : ∀ c, ε c * thetaConstant M τ (σ c) = 0 := fun c => by
    simpa using congrFun hBound c
  have hsup : (⨆ c, ‖thetaConstant M τ c‖) = 0 := by
    simp only [theta_eq_zero_of_scaled_perm_zero hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end ArithmeticCore.AbelianHeights2
