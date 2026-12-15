/- Reading edition
Combines two level-dependent multiplier facts, taking the product of their levels, to
prove the squared theta multiplier times the determinant equals one.
-/

module
public import P.AbelianHeights.T.ThetaTransformationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

theorem theta_multiplier_det_identity (hL : thetaTransformMatrixDetermined)
    (hN : thetaMultiplierSquareDet) : thetaMultiplierDetIdentity := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM hMCondition γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) hMCondition) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) hMCondition) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end ArithmeticCore.AbelianHeights2
