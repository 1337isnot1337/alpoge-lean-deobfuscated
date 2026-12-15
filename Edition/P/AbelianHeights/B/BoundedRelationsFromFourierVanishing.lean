/- Reading edition
Assuming low Fourier coefficient vanishing forces zero, proves that theta constants, frame
thetas and Jacobian thetas satisfy bounded polynomial relations with explicit height
constants bounded below by 2^g.
-/

module
public import P.AbelianHeights.T.ThetaRelationsFromBoundedExpansions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem two_pow_le_determinantHeightConst (g : ℕ) : 2 ^ g ≤ determinantHeightConst g := by
  unfold determinantHeightConst
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem two_pow_le_jacobianHeightConst (g : ℕ) : 2 ^ g ≤ jacobianHeightConst g := by
  unfold jacobianHeightConst
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem thetaConstant_hasBoundedThetaRelation (hM : 0 < M) {C : ℕ} (hVanishing14 : lowFourierVanishingImpliesZero g M C) (hC : 1 ≤ C)
    (a : ThetaCharacteristic g M) :
    hasBoundedThetaRelation (radicalInstanceSize g M 1 (2 ^ g) 0 C 1) M 1 fun τ => thetaConstant M τ a := by
  refine theta_relation_of_bounded_expansion hM hVanishing14 hC le_rfl le_rfl one_pos _ (thetaGenerator M a) (fun κ => twistedThetaConstant κ a)
    (theta_constant_mem_jacobian_algebra M a) (fun x => by rw [scaledThetaConstant_apply, pow_one]) (fun Γ => ?_)
    fun κ => (bounded_expansion_theta_constant hM (κ.1 a)).root_pow_smul hM _
  rw [transport_twistedThetaConstant hM, Nat.cast_one, one_smul]

theorem frameTheta_hasBoundedThetaRelation (hM : 0 < M) {C : ℕ} (hVanishing14 : lowFourierVanishingImpliesZero g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    hasBoundedThetaRelation (radicalInstanceSize g M (determinantWeight g) (determinantHeightConst g) (determinantExponent g) C (M ^ (2 * normalizedDimensionGain g))) M (thetaFrameExponent g)
      fun τ => thetaFrameDeterminant M τ f := by
  refine theta_relation_of_bounded_expansion (k := thetaFrameExponent g) hM hVanishing14 hC (by unfold thetaFrameExponent; omega) (two_pow_le_determinantHeightConst g)
    (pow_pos hM _) _ (frameJacobianForm M f) (fun κ => ((M : ℂ) ^ (2 * normalizedDimensionGain g)) • twistedFrameTheta κ f)
    (frame_jacobian_form_mem_algebra M f) (frameJacobianForm_apply M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, transport_twistedFrameTheta hM, Nat.cast_pow]
  · rw [twistedFrameTheta, smul_comm]
    exact (bounded_expansion_determinant hM (κ.1 ∘ f)).root_pow_smul hM _

theorem jacobianTheta_hasBoundedThetaRelation (hM : 0 < M) {C : ℕ} (hVanishing14 : lowFourierVanishingImpliesZero g M C) (hC : 1 ≤ C)
    (E : Fin g → ThetaCharacteristic g M) :
    hasBoundedThetaRelation (radicalInstanceSize g M (g + 2) (jacobianHeightConst g) (jacobianExponent g) C (M ^ g)) M (g + 2)
      fun τ => gradientThetaDet M τ E := by
  refine theta_relation_of_bounded_expansion hM hVanishing14 hC (by omega) (two_pow_le_jacobianHeightConst g) (pow_pos hM _) _ (scaledGradientDet M E)
    (fun κ => ((M : ℂ) ^ g) • twistedJacobianTheta κ E) (scaled_gradient_mem_jacobian_algebra M E) (scaledGradientDet_apply M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, transport_twistedJacobianTheta hM, Nat.cast_pow]
  · rw [twistedJacobianTheta, smul_comm]
    exact (bounded_expansion_jacobian hM (κ.1 ∘ E)).root_pow_smul hM _

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
