/- Reading edition
Combines Galois conjugation of theta values, projective stabilizer orbit determination,
stabilizer invariance of theta relation ideals and Galois descent to assemble the field of
definition result for theta constants.
-/

module
public import P.AbelianHeights.G.GaloisDescentThetaIdeals

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem mem_thetaRelationIdeal_iff2 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔
      ∀ z, eval (fun c => thetaSeries M τ z c) (P.map i) = 0 := by
  rw [thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem scaleCharacteristic_one (hM : 0 < M) (c : ThetaCharacteristic g M) :
    scaleCharacteristic hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [scaleCharacteristic, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem galoisTwistPhase_one (c : ThetaCharacteristic g M) : galoisTwistPhase M 1 c = 1 := by
  simp [galoisTwistPhase, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem galois_fixes_rootOfUnityLevelSq (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (rootOfUnityLevelSq M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [rootOfUnityLevelSq, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem theta_field_definition_at_level (hM : 0 < M)
    (hNonvanishing12 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → thetaConstant M τ ≠ 0)
    (hC : ComplexAutThetaTransformation g M hM) (hS : thetaProjectiveDeterminesOrbit g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      IsProjectiveThetaStabilizer M γ → sourceSiegel τ →
        thetaRelationIdeal ℂ (RingHom.id ℂ) (siegelAction γ τ) M = thetaRelationIdeal ℂ (RingHom.id ℂ) τ M)
    (hD : galoisStableIdealDescends) : ComplexThetaIdealInBaseChange g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨kappa, hYScale⟩ := hy
  have hFixedFieldAction : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using galois_fixes_rootOfUnityLevelSq hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (scaleCharacteristic_one hM c).symm) τ hτ
    simp only [galoisTwistPhase_one, one_mul, Equiv.refl_apply] at hθ hrel
    have hTauPrimeScaleY : thetaConstant M τ' = (κ * φ kappa) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [hYScale] at this
      simpa [hφ, mul_assoc] using this
    have hKappaNeZero : kappa ≠ 0 := by
      rintro rfl
      exact hNonvanishing12 τ hτ (by simpa using hYScale)
    have hTauPrimeScaleTau : thetaConstant M τ' = (κ * φ kappa / kappa) • thetaConstant M τ := by
      rw [hTauPrimeScaleY, hYScale, smul_smul, div_mul_cancel₀ _ hKappaNeZero]
    have hScaleRatioNeZero : κ * φ kappa / kappa ≠ 0 := by
      intro h0
      exact hNonvanishing12 τ' hτ' (by rw [hTauPrimeScaleTau, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, hScaleRatioNeZero, hTauPrimeScaleTau⟩
    rw [← hR γ τ hγ hτ, mem_thetaRelationIdeal_iff2, MvPolynomial.map_id]
    rw [mem_thetaRelationIdeal_iff2, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (thetaRelationIdeal ℂ (RingHom.id ℂ) τ M) =
      thetaRelationIdeal L i τ M := by
    ext P
    rw [Ideal.mem_comap, mem_thetaRelationIdeal_iff2, mem_thetaRelationIdeal_iff2, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ hFixedFieldAction

theorem theta_field_definition_assembly_proof : thetaFieldDefinitionAssembly := by
  intro hNonvanishing12 hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, hMThreePos, h₃⟩ := hR g
  obtain ⟨M₄, hMFourPos, h₄⟩ := hNonvanishing12 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have hMFourDvdM : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact theta_field_definition_at_level M hM (h₄ M hM hMFourDvdM) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end ArithmeticCore.AbelianHeights2
