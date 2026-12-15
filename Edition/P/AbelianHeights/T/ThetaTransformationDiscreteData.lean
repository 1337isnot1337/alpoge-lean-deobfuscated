/- Reading edition
Encodes a theta chart transformation by its permutation and root of unity exponents modulo
8M², and proves two transformations with equal data act identically on the theta Jacobian
algebra.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraGrading
public import P.AbelianHeights.T.ThetaChartTransformationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def ThetaChartTransformation.discreteData2 {M : ℕ} (Γ : ThetaChartTransformation g M) : Equiv.Perm (ThetaCharacteristic g M) ×
    (ThetaCharacteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.offset3 : ZMod (8 * M ^ 2)),
    (Γ.slope2 : ZMod (8 * M ^ 2)))

private theorem discriminantTwistRoot_ne_zero (M : ℕ) : thetaRootOfUnity M ≠ 0 := exp_ne_zero _

private theorem discriminantTwistRoot_pow_order {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem discriminantTwistRoot_pow_congr {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : thetaRootOfUnity M ^ n = thetaRootOfUnity M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (thetaRootOfUnity M) (8 * M ^ 2), pow_mul (thetaRootOfUnity M) (8 * M ^ 2), discriminantTwistRoot_pow_order hM, one_pow, one_pow, h]

private theorem smul_root_pow_cancel {M n : ℕ} {F G : SiegelChartAlgebra g}
    (h : thetaRootOfUnity M ^ n • F = thetaRootOfUnity M ^ n • G) : F = G := by
  have hc : thetaRootOfUnity M ^ n ≠ 0 := pow_ne_zero n (discriminantTwistRoot_ne_zero M)
  have h' := congrArg (fun H : SiegelChartAlgebra g => (thetaRootOfUnity M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem lift_thetaCoordinate_eq_of_data {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaChartTransformation g M}
    (h : Γ.discreteData2 = Γ'.discreteData2) (b : ThetaCharacteristic g M) :
    Γ.comap7 (thetaGenerator M b) = Γ'.comap7 (thetaGenerator M b) := by
  have hPermEq2 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hExponentEq4 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.theta_constants_transform a
  have h2 := Γ'.theta_constants_transform a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := hPermEq2 ▸ hb
  rw [hb] at h1
  rw [hb', ← discriminantTwistRoot_pow_congr hM (hExponentEq4 a)] at h2
  exact smul_root_pow_cancel (h1.symm.trans h2)

private theorem lift_gradientDet_eq_of_data {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaChartTransformation g M}
    (h : Γ.discreteData2 = Γ'.discreteData2) (E : Fin g → ThetaCharacteristic g M) :
    Γ.comap7 (scaledGradientDet M E) = Γ'.comap7 (scaledGradientDet M E) := by
  have hPermEq2 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hExponentEq4 : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have hLevelEq : (Γ.offset3 : ZMod (8 * M ^ 2)) = Γ'.offset3 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.scaled_gradient_det_transform E'
  have h2 := Γ'.scaled_gradient_det_transform E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := hPermEq2 ▸ hb
  have hsum : ((Γ.offset3 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.offset3 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [hLevelEq]
    simp only [hExponentEq4]
  rw [hb] at h1
  rw [hb', ← discriminantTwistRoot_pow_congr hM hsum] at h2
  exact smul_root_pow_cancel (h1.symm.trans h2)

theorem ThetaChartTransformation.lift_eq_on_jacobianAlgebra_of_data {M : ℕ} (hM : 0 < M) {Γ Γ' : ThetaChartTransformation g M}
    (h : Γ.discreteData2 = Γ'.discreteData2) {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) : Γ.comap7 F = Γ'.comap7 F := by
  have hvol : (Γ.slope2 : ZMod (8 * M ^ 2)) = Γ'.slope2 := congrArg (fun k => k.2.2.2) h
  refine theta_jacobian_algebra_induction (p := fun F => Γ.comap7 F = Γ'.comap7 F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g), AlgHom.commutes, AlgHom.commutes]
  · exact lift_thetaCoordinate_eq_of_data hM h
  · exact lift_gradientDet_eq_of_data hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => thetaGenerator M (f s)) i F
    have hFunEq : (fun s => Γ.comap7 (v s)) = fun s => Γ'.comap7 (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact lift_thetaCoordinate_eq_of_data hM h (f s)
    have h1 := Γ.normalized_jacobian_pullback v
    have h2 := Γ'.normalized_jacobian_pullback v
    rw [hFunEq, h2, discriminantTwistRoot_pow_congr hM hvol] at h1
    exact smul_root_pow_cancel h1.symm

end ArithmeticCore.AbelianHeights2
