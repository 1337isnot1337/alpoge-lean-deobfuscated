/- Reading edition
Shows how generators of a cone quotient algebra map into the theta function field,
matching theta constants and frame determinants, and builds derivations satisfying the
partner identity for relation coefficients.
-/

module
public import P.AbelianHeights.F.FrameDerivationsOnThetaConstants
public import P.AbelianHeights.T.ThetaRelationCoefficientEvaluation
public import P.AbelianHeights.C.CharacterRelationsThroughThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift

open MvPolynomial ArithmeticCore.AbelianHeights2 ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence Matrix Complex

variable {g M : ℕ}

theorem inv_c_mem_localization (T : ThetaConeRealization g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : ThetaFiberFractionField g)⁻¹ ∈ adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N o) := by
  obtain ⟨q, hq⟩ := hc
  have hqNe : (q : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have hcNe8 : (T.c : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 T.hCPos9.ne'
  have hch := T.character_image_ne_zero o
  have e : (T.c : ThetaFiberFractionField g)⁻¹ = (q : ThetaFiberFractionField g) *
      algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.ch o)) *
        (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N o))⁻¹ := by
    rw [T.scaledCharacter_algebraMap, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem frame_value_mem_range (T : ThetaConeRealization g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    baseToFiberField g (frameJacobianForm M f) ∈ (algebraMap (T.CharacterLocalization N o) (ThetaFiberFractionField g)).range := by
  have hcNe8 : (T.c : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 T.hCPos9.ne'
  refine ⟨⟨(T.c : ThetaFiberFractionField g)⁻¹, inv_c_mem_localization T hN hc o⟩ *
    algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N o) (T.cone.coordinateClass (T.cone.W (T.frameEquiv.symm f))), ?_⟩
  rw [map_mul, T.characterLocalization_algebraMap_comp]
  show (T.c : ThetaFiberFractionField g)⁻¹ * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.cone.W (T.frameEquiv.symm f))) = _
  rw [T.coordinateToFiber_class, T.hWEvaluation, Equiv.apply_symm_apply, lift_natCast_mul, ← mul_assoc,
    inv_mul_cancel₀ hcNe8, one_mul]

theorem algebraMap_theta_generator (T : ThetaConeRealization g M) (a : T.cone.θ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (X (.inl a))) = baseToFiberField g (thetaGenerator M (T.thetaEquiv a)) := by
  simpa using CyclotomicSpecialization.ThetaConeRealization.algebraMap_theta_variable T (T.thetaEquiv a)

theorem algebraMap_frame_generator (T : ThetaConeRealization g M) (φ : T.cone.Φ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.cone.W φ)) =
      T.c * baseToFiberField g (frameJacobianForm M (T.frameEquiv φ)) := by
  rw [T.coordinateToFiber_class, T.hWEvaluation, lift_natCast_mul]

theorem frameOp_finset_sum {ι : Type} [Fintype ι] (f : Frame g M) (i : ExtendedSymmetricIndex g) (w : ι → ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i (∑ c, w c) = ∑ c, cramerContraction f i (w c) := by
  simp only [frameCombination_eq_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem algebraMap_relation_coeff (T : ThetaConeRealization g M) (R : ThetaCharacteristic g M → EvenChar g M →
    EvenChar g M → ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : EvenChar g M)
    (c : T.cone.θ) :
    algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (Ideal.Quotient.mk T.cone.I ((thetaConeData T R U).R a e e' c)) =
      aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M))
        fun b => baseToFiberField g (thetaGenerator M b)) (R (T.thetaEquiv a) e e' (T.thetaEquiv c)) := by
  show ((algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [map_aeval_int24]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass T.root) = _
    rw [T.coordinateClass_algebraMap_eq, T.hRhoRoot, fractionToFiberField_const]
    rfl
  | some b =>
    show algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm b)))) = _
    rw [algebraMap_theta_generator, Equiv.apply_symm_apply]
    rfl

theorem exists_derivations_partner_identity (T : ThetaConeRealization g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M →
      ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ} (hR : IsGradientRelationFamily s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : ThetaCharacteristic g M) (φ : T.cone.Φ)
    (i : ExtendedSymmetricIndex g) :
    ∃ (v : Matrix (Fin g) (Fin g) (ThetaFiberFractionField g)) (d : ThetaCharacteristic g M → Derivation ℤ (ThetaFiberFractionField g) (ThetaFiberFractionField g)),
      (∀ c j, d c (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (X (.inl (T.thetaEquiv.symm (T.frameEquiv φ j)))))) =
        if i = j then algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (fiberTheta M a / fiberTheta M c) ∈
        chart2 (adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N o)) (fiberTheta M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (fiberFieldDerivation l (fiberTheta M c / fiberTheta M c₀) /
          (fiberTheta M c / fiberTheta M c₀) * fiberFieldDerivation j z)) ∧
      (∀ o (e e' : ThetaCharacteristic g M), scaledThetaGradientEntry M e ⬝ᵥ v *ᵥ scaledThetaGradientEntry M e' ∈
        adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator N o)) ∧
      ∀ a (e e' : EvenChar g M), 2 ^ g * algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (scaledThetaGradientEntry M e.1 ⬝ᵥ v *ᵥ scaledThetaGradientEntry M e'.1) =
        ∑ c, algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (Ideal.Quotient.mk T.cone.I ((thetaConeData T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.frameEquiv φ
  have B := fun o => (T.exists_coefficient_data (M := M) hN hN2 o).choose
  have hW := fun o => frame_value_mem_range T hN hc o
  let d : ThetaCharacteristic g M → Derivation ℤ (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
    fun c => (T.c : ℤ) • (frameDerivation2 f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : ThetaFiberFractionField g) * frameDerivation2 f i c z := by
    intro c z
    show (T.c : ℤ) • frameDerivation2 f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have hPairing : ∀ e e' : ThetaCharacteristic g M, scaledThetaGradientEntry M e ⬝ᵥ ((T.c : ThetaFiberFractionField g) • symmetricCofactorMatrix f i) *ᵥ
      scaledThetaGradientEntry M e' = (T.c : ThetaFiberFractionField g) * cramerContraction f i (baseScaleInFiber g • baseThetaGradientPairVector M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, gradient_borderMatrix_pairing, smul_eq_mul]
  refine ⟨(T.c : ThetaFiberFractionField g) • symmetricCofactorMatrix f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, algebraMap_theta_generator, Equiv.apply_symm_apply, frameDerivation_frame_eq_ite, algebraMap_frame_generator]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (frameDerivation_ratio_mem_chart hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, frameDerivation_change_base f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [hPairing]
    obtain ⟨b, hb⟩ := frameCombination_mem_range (hW o) f i ((B o).scaled_base_pair_mem_gradient_span hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := relation_family_expresses_partner_form hR (T.thetaEquiv a) e e'
    rw [hPairing]
    simp only [algebraMap_relation_coeff, hd, algebraMap_theta_generator, frameDerivation_thetaConstant]
    calc (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M (T.thetaEquiv a)) ^ 2 *
          ((T.c : ThetaFiberFractionField g) * cramerContraction f i (baseScaleInFiber g • baseThetaGradientPairVector M e.1 e'.1))
        = (T.c : ThetaFiberFractionField g) * cramerContraction f i
            (((2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M (T.thetaEquiv a)) ^ 2) •
              (baseScaleInFiber g • baseThetaGradientPairVector M e.1 e'.1)) := by
          simp only [cramerContraction_smul]
          ring
      _ = ∑ c', aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M))
            fun b => baseToFiberField g (thetaGenerator M b)) (R (T.thetaEquiv a) e e' c') *
              ((T.c : ThetaFiberFractionField g) * cramerContraction f i (thetaConstantGradient M c')) := by
          rw [key, frameOp_finset_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [cramerContraction_smul]
          ring
      _ = _ := (Equiv.sum_comp T.thetaEquiv fun c' => aeval (fun o : Option (ThetaCharacteristic g M) =>
            o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M)) fun b => baseToFiberField g (thetaGenerator M b))
              (R (T.thetaEquiv a) e e' c') * ((T.c : ThetaFiberFractionField g) * cramerContraction f i (thetaConstantGradient M c'))).symm

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift
