/- Reading edition
Defines theta constants, Jacobian thetas and frame thetas twisted by powers of an
eighth-level root of unity, and proves that transport along a modular symmetry recovers
the untwisted functions.
-/

module
public import P.AbelianHeights.T.ThetaRelationBudgets
public import P.AbelianHeights.T.ThetaTransformationDiscreteData
public import P.AbelianHeights.T.ThetaChartTransformationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex ArithmeticCore.HeightUnderFieldExtension

variable {g M : ℕ}

def twistedThetaConstant (κ : ActionSignature g M) (a : ThetaCharacteristic g M) : SiegelChartAlgebra g :=
  thetaRootOfUnity M ^ (κ.2.1 a).val • thetaGenerator M (κ.1 a)

def twistedJacobianTheta (κ : ActionSignature g M) (E : Fin g → ThetaCharacteristic g M) : SiegelChartAlgebra g :=
  thetaRootOfUnity M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • scaledGradientDet M (κ.1 ∘ E)

def twistedFrameTheta (κ : ActionSignature g M) (f : Frame g M) : SiegelChartAlgebra g :=
  thetaRootOfUnity M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • frameJacobianForm M (κ.1 ∘ f)

private theorem discriminant_twist_root_pow_order {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem twistRoot_pow_cast_val {M : ℕ} (hM : 0 < M) (k : ℕ) :
    thetaRootOfUnity M ^ (k : ZMod (8 * M ^ 2)).val = thetaRootOfUnity M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, discriminant_twist_root_pow_order hM, one_pow, one_mul]

private theorem map_smul_eq_prod_smul (c : ExtendedSymmetricIndex g → ℂ) (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) :
    normalizedJacobian (fun s => c s • F s) = (∏ s, c s) • normalizedJacobian F := by
  have h : holomorphicAlgebra.jacobianDet6 (fun s => c s • F s) =
      algebraMap ℂ (SiegelChartAlgebra g) (∏ s, c s) * holomorphicAlgebra.jacobianDet6 F := by
    unfold holomorphicAlgebra.jacobianDet6
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold normalizedJacobian
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem transport_twistedThetaConstant (hM : 0 < M) (Γ : ThetaChartTransformation g M) (a : ThetaCharacteristic g M) :
    Γ.comap7 (twistedThetaConstant Γ.discreteData2 a) = thetaGenerator M a := by
  rw [twistedThetaConstant, ThetaChartTransformation.discreteData2, twistRoot_pow_cast_val hM, map_smul, ← Γ.theta_constants_transform a]

theorem transport_twistedJacobianTheta (hM : 0 < M) (Γ : ThetaChartTransformation g M) (E : Fin g → ThetaCharacteristic g M) :
    Γ.comap7 (twistedJacobianTheta Γ.discreteData2 E) = scaledGradientDet M E := by
  have hk : ((Γ.offset3 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.offset3 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.comap7 (thetaRootOfUnity M ^ ((Γ.offset3 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • scaledGradientDet M (Γ.perm ∘ E)) = _
  rw [hk, twistRoot_pow_cast_val hM, map_smul, ← Γ.scaled_gradient_det_transform E]

theorem transport_twistedFrameTheta (hM : 0 < M) (Γ : ThetaChartTransformation g M) (f : Frame g M) :
    Γ.comap7 (twistedFrameTheta Γ.discreteData2 f) = frameJacobianForm M f := by
  have key : frameJacobianForm M f = thetaRootOfUnity M ^ (Γ.slope2 + ∑ s, Γ.exponent (f s)) •
      Γ.comap7 (frameJacobianForm M (Γ.perm ∘ f)) := by
    have hθ : (fun s => thetaGenerator M (f s)) =
        fun s => thetaRootOfUnity M ^ Γ.exponent (f s) • Γ.comap7 (thetaGenerator M (Γ.perm (f s))) :=
      funext fun s => Γ.theta_constants_transform (f s)
    rw [frameJacobianForm, hθ, map_smul_eq_prod_smul, Γ.normalized_jacobian_pullback, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.slope2 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.slope2 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.comap7 (thetaRootOfUnity M ^ ((Γ.slope2 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • frameJacobianForm M (Γ.perm ∘ f)) = _
  rw [hk, twistRoot_pow_cast_val hM, map_smul, ← key]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
