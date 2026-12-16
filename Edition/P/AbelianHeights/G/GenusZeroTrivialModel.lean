/- Reading edition
In dimension zero the theta coordinate field collapses to the base field, so a trivial
model with whole algebra and coefficient one exists, with archimedean norm equal to one.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem theta_field_dim_zero_eq_bot {M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F)
    (h0 : ρ (X (zeroCharacteristic hM)) ≠ 0) : thetaFunctionField hM ρ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [thetaFunctionField, IntermediateField.adjoin_le_iff]
  rintro _ ⟨c, rfl⟩
  change ρ (X c) / ρ (X (zeroCharacteristic hM)) ∈ ((⊥ : IntermediateField L F) : Set F)
  rw [Subsingleton.elim c (zeroCharacteristic hM), div_self h0]
  exact one_mem _

private theorem algebra_map_surjective_dim_zero {M : ℕ} (hM : 0 < M) {L : Type}
    [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic 0 M) L →ₐ[L] F) (h0 : ρ (X (zeroCharacteristic hM)) ≠ 0) :
    Function.Surjective (algebraMap L (thetaFunctionField hM ρ)) := by
  intro k
  have hk : (k : F) ∈ (⊥ : IntermediateField L F) :=
    theta_field_dim_zero_eq_bot hM ρ h0 ▸ k.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hk
  exact ⟨a, Subtype.ext ha⟩

private def trivialTopFormModel {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) : ImportedTopFormModel L K 0 where
  ring := ⊤
  ringFinitelyGenerated := by
    have htop : (⊤ : Subalgebra L K) = ⊥ :=
      eq_bot_iff.mpr fun x _ => Algebra.mem_bot.mpr (h x)
    rw [htop]
    exact Subalgebra.fg_bot
  isFractionRing := by
    have : FaithfulSMul (⊤ : Subalgebra L K) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    exact IsFractionRing.of_field _ _ fun z => ⟨⟨z, Algebra.mem_top⟩, 1, by simp⟩
  coord := Fin.elim0
  isTranscendenceBasis := by
    have : Algebra.IsAlgebraic L K := ⟨fun x => by
      obtain ⟨a, rfl⟩ := h x
      exact isAlgebraic_algebraMap a⟩
    refine ⟨algebraicIndependent_empty_type, fun s hs _ => ?_⟩
    have hempty := hs.isEmpty_of_isAlgebraic
    rw [Set.range_eq_empty, Set.isEmpty_coe_sort.mp hempty]
  coeff := 1
  coeff_ne_zero := one_ne_zero

private theorem trivial_model_arch_norm_eq_one {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) (s : L →+* ℂ) :
    (trivialTopFormModel h).archSqNorm2 s = 1 := by
  set m := trivialTopFormModel h
  have hsurj : Function.Surjective (algebraMap L m.ring) := fun y => by
    obtain ⟨a, ha⟩ := h y.1
    exact ⟨a, Subtype.ext ha⟩
  have hinj : Function.Injective (algebraMap L m.ring) := fun a b hab =>
    (algebraMap L K).injective (congrArg Subtype.val hab)
  let e : L ≃+* m.ring := RingEquiv.ofBijective (algebraMap L m.ring) ⟨hinj, hsurj⟩
  have hSum : ∀ z : Fin 0 → ℂ,
      ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
        (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 = 1 := by
    intro z
    let φ₀ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      ⟨s.comp e.symm.toRingHom, RingHom.ext fun a => congrArg s (e.symm_apply_apply a),
        fun j => j.elim0⟩
    have huniq : ∀ φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧
        ∀ j, φ (m.coord j) = z j}, φ = φ₀ := fun φ =>
      Subtype.ext <| RingHom.ext fun x => by
        obtain ⟨a, rfl⟩ := hsurj x
        exact (RingHom.congr_fun φ.2.1 a).trans (RingHom.congr_fun φ₀.2.1 a).symm
    rw [tsum_eq_single φ₀ fun φ hφ => (hφ (huniq φ)).elim]
    change (‖φ₀.1 1‖₊ : ENNReal) ^ 2 = 1
    simp
  simp only [ImportedTopFormModel.archSqNorm2, hSum, lintegral_const, one_mul]
  rw [volume_pi, Measure.pi_univ]
  simp

theorem dim_zero_model_exists : genusZeroRegularModel := by
  intro M hM L _ F _ _ ρ h0
  refine ⟨trivialTopFormModel (algebra_map_surjective_dim_zero hM ρ h0), fun s => ?_⟩
  rw [trivial_model_arch_norm_eq_one]
  exact ⟨one_pos, ENNReal.one_lt_top⟩

end ArithmeticCore.AbelianHeights2
