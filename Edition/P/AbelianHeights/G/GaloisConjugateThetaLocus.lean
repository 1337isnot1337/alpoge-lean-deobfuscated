/- Reading edition
Combines character, twist and nonvanishing inputs to show that Galois conjugates of theta
constant and theta value points, twisted by root-of-unity factors, remain in the theta
image locus.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private lemma untwisted_inl_eq (φ : ℂ ≃+* ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) :
    untwistedAutThetaPoint φ σ ε τ z (Sum.inl (σ c)) = φ (thetaConstant M τ c) / ε c := by
  simp [untwistedAutThetaPoint]

private lemma untwisted_inr_eq (φ : ℂ ≃+* ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) :
    untwistedAutThetaPoint φ σ ε τ z (Sum.inr (σ c)) = φ (thetaSeries M τ z c) / ε c := by
  simp [untwistedAutThetaPoint]

private lemma complete_system_nonempty {T : Finset (ThetaCharacteristic g M)}
    (hT : isCompleteCharacteristicSystem M T) : ∃ c, c ∈ T := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from
      fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨c, hc⟩

private lemma thetaConstant_ne_zero_of_monomial {τ : Matrix (Fin g) (Fin g) ℂ}
    {T : Finset (ThetaCharacteristic g M)} (h : eval (thetaConstantVector M τ) (characteristicMonomial T) ≠ 0)
    {c : ThetaCharacteristic g M} (hc : c ∈ T) : thetaConstant M τ c ≠ 0 := by
  simp only [characteristicMonomial, map_prod, eval_X, thetaConstantVector] at h
  exact Finset.prod_ne_zero_iff.mp h c hc

private lemma theta_factor_ne_zero (hScaled8 : TwistPhaseBasicProperties) (hM : 0 < M) (k : ℕ)
    (c : ThetaCharacteristic g M) : galoisTwistPhase M k c ≠ 0 := fun h => by
  have := (hScaled8 g M hM k).1 c
  rw [h, norm_zero] at this
  exact zero_ne_one this

private lemma thetaTransform_mem (hχ : completeSystemMonomialNonzero)
    (hT : ScalingPreservesCompleteSystems) (hWitness : ThetaNonvanishing2) (hScaled8 : TwistPhaseBasicProperties) {M₁ : ℕ}
    (hB : ∀ M : ℕ, 0 < M → M₁ ∣ M → ∀ x ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) →
      (∃ c : ThetaCharacteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaPointImage g M)
    (hM : 0 < M) (h4 : 4 ∣ M) (h1 : M₁ ∣ M) (hSumZero9 : AutThetaPointIdealVanishing g M hM)
    (φ : ℂ ≃+* ℂ) (k : ℕ) (hk : Nat.Coprime k M)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (hσ : ∀ c, σ c = scaleCharacteristic hM k c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ) (z : Fin g → ℂ) :
    untwistedAutThetaPoint φ σ (galoisTwistPhase M k) τ z ∈ thetaPointImage g M := by
  obtain ⟨T₀, hT₀, hNonzero⟩ := hχ g M hM h4 τ hτ
  refine hB M hM h1 _ (fun P hP => hSumZero9 φ k hk hφ σ hσ τ hτ z P hP)
    ⟨T₀.map σ.toEmbedding, hT g M hM k h4 hk σ hσ T₀ hT₀, ?_⟩ ?_
  · simp only [characteristicMonomial, map_prod, eval_X, Finset.prod_map, Equiv.coe_toEmbedding,
      untwisted_inl_eq]
    exact Finset.prod_ne_zero_iff.mpr fun c hc =>
      div_ne_zero ((map_ne_zero φ).mpr (thetaConstant_ne_zero_of_monomial hNonzero hc))
        (theta_factor_ne_zero hScaled8 hM k c)
  · have h2 : 2 ≤ M := Nat.le_of_dvd hM (dvd_trans (by norm_num) h4)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hWitness g M τ z h2 hτ)
    refine ⟨σ c, ?_⟩
    rw [untwisted_inr_eq]
    exact div_ne_zero ((map_ne_zero φ).mpr hc) (theta_factor_ne_zero hScaled8 hM k c)

theorem galois_twist_preserves_theta_locus : VanishingToProjectiveTransformation := by
  intro hB hχ hT hWitness hExistsLevel2 hScaled8 g
  obtain ⟨M₁, hM₁, hB⟩ := hB g
  obtain ⟨M₂, hM₂, hExistsLevel2⟩ := hExistsLevel2 g
  refine ⟨Nat.lcm 4 (Nat.lcm M₁ M₂), Nat.lcm_pos (by norm_num) (Nat.lcm_pos hM₁ hM₂), ?_⟩
  intro M hM hLcmDvdM hSumZero9 φ k hk hφ σ hσ τ hτ
  have h4 : 4 ∣ M := dvd_trans (Nat.dvd_lcm_left _ _) hLcmDvdM
  have h1 : M₁ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) hLcmDvdM
  have h2 : M₂ ∣ M := dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) hLcmDvdM
  have hmem := thetaTransform_mem hχ hT hWitness hScaled8 hB hM h4 h1 hSumZero9 φ k hk hφ σ hσ
    τ hτ
  simp only [thetaPointImage, Set.mem_ofPred_eq] at hmem
  choose basePoint14 hPointMem10 finite_coord_valuations_below_one sf scaleFactor18 hxf using hmem
  have hε : ∀ c : ThetaCharacteristic g M, galoisTwistPhase M k c ≠ 0 := theta_factor_ne_zero hScaled8 hM k
  have hinl : ∀ z c, sf z * thetaConstant M (basePoint14 z) (σ c) =
      φ (thetaConstant M τ c) / galoisTwistPhase M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inl (σ c))
    simp only [untwisted_inl_eq, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      thetaConstantVector] at this
    exact this.symm
  have hinr : ∀ z c, scaleFactor18 z * thetaSeries M (basePoint14 z) (finite_coord_valuations_below_one z) (σ c) =
      φ (thetaSeries M τ z c) / galoisTwistPhase M k c := by
    intro z c
    have := congrFun (hxf z) (Sum.inr (σ c))
    simp only [untwisted_inr_eq, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨T₀, hT₀, hNonzero⟩ := hχ g M hM h4 τ hτ
  obtain ⟨c₀, hc₀⟩ := complete_system_nonempty hT₀
  have hs : ∀ z, sf z ≠ 0 := fun z h => by
    have := hinl z c₀
    rw [h, zero_mul] at this
    exact div_ne_zero ((map_ne_zero φ).mpr (thetaConstant_ne_zero_of_monomial hNonzero hc₀))
      (hε c₀) this.symm
  refine ⟨basePoint14 0, (sf 0)⁻¹, hPointMem10 0, funext fun c => ?_, fun z => ?_⟩
  · have h0 := hinl 0 c
    rw [eq_div_iff (hε c)] at h0
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [← h0]
    field_simp [hs 0]
  · have hEvalProportional : ProjectivelyEqualThetaConstants M (basePoint14 z) (basePoint14 0) := by
      refine ⟨sf z / sf 0, div_ne_zero (hs z) (hs 0), funext fun c => ?_⟩
      have h0 := hinl 0 (σ.symm c)
      have hz := hinl z (σ.symm c)
      rw [Equiv.apply_symm_apply] at h0 hz
      rw [← hz] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (hs 0)]
      linear_combination h0
    obtain ⟨z', κ, hκ, hShiftRelation⟩ :=
      hExistsLevel2 M hM h2 (basePoint14 z) (basePoint14 0) (hPointMem10 z) (hPointMem10 0) hEvalProportional (finite_coord_valuations_below_one z)
    refine ⟨scaleFactor18 z / κ, z', funext fun c => ?_⟩
    have hp := congrFun hShiftRelation (σ c)
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul] at hp
    have hr := hinr z c
    rw [eq_div_iff (hε c)] at hr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp, ← hr]
    field_simp

end ArithmeticCore.AbelianHeights2
