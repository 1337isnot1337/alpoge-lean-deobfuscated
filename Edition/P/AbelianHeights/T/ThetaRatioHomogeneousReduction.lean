/- Reading edition
Expresses homogeneous polynomial values under a specialization as a power of the base
coordinate times their evaluation at theta ratios, and uses this to reduce the ratio model
statement.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem aeval_mul_of_is_homogeneous15 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegreeEq : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegreeEq]
  ring

private theorem coe_aeval_ratio_eq {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    ((aeval (thetaRatio2 hM ρ) P : thetaFunctionField hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (zeroCharacteristic hM))) P := by
  change (thetaFunctionField hM ρ).val (aeval (thetaRatio2 hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem homogeneous_eval_factor {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (h0 : ρ (X (zeroCharacteristic hM)) ≠ 0) {P : MvPolynomial (ThetaCharacteristic g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (zeroCharacteristic hM)) ^ e *
      ((aeval (thetaRatio2 hM ρ) P : thetaFunctionField hM ρ) : F) := by
  rw [coe_aeval_ratio_eq, ← aeval_mul_of_is_homogeneous15 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem adjoin_range_ratios_eq_top {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (thetaRatio2 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (thetaFunctionField hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem theta_ratio_model_reduction : thetaRatioModelReduction := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB hEBound hySpec hyb h0 hx
  classical
  have hAe := homogeneous_eval_factor hM ρ h0 hA
  have hBe := homogeneous_eval_factor hM ρ h0 hB
  have ha : (aeval (thetaRatio2 hM ρ) A : thetaFunctionField hM ρ) ≠ 0 := by
    intro h
    apply hEBound
    rw [hAe, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (thetaRatio2 hM ρ) B : thetaFunctionField hM ρ) ≠ 0 := by
    intro h
    apply hySpec
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (thetaRatio2 hM ρ) : Finset (thetaFunctionField hM ρ)) :
        Set (thetaFunctionField hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_range_ratios_eq_top hM ρ
  obtain ⟨m, hmBound, hcoeff⟩ := hTop L (thetaFunctionField hM ρ) g _ hS x
    (aeval (thetaRatio2 hM ρ) B /
      (aeval (thetaRatio2 hM ρ) A * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, hmBound, ?_⟩
  have hcoe : ((algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) : thetaFunctionField hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, hAe, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end ArithmeticCore.AbelianHeights2
