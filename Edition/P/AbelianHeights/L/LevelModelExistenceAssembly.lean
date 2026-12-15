/- Reading edition
Combines cyclotomic, bijectivity and reflection inputs with level hypotheses to construct
the required number-field model. Uses the fact that level-one normalized coordinates are
constantly one.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private lemma level_one_coords_eq_one (hScaled8 : TwistPhaseBasicProperties) (g M : ℕ) (hM : 0 < M) :
    (galoisTwistPhase M 1 : ThetaCharacteristic g M → ℂ) = fun _ => 1 :=
  funext ((hScaled8 g M hM 1).2.2)

theorem level_model_exists_of_inputs : ConjugationStepsImplyNormalizedRef := by
  intro hcyc hbij hScaled8 hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨hyMem, hyProp⟩ := hy
    have hLevelOne := level_one_coords_eq_one hScaled8 g M hM
    have hKerEq10 : RingHom.ker ρ =
        thetaRelationIdeal2 L i τ M (Equiv.refl _) (galoisTwistPhase M 1) := by
      rw [hLevelOne, hrefl]
      exact hρ
    have hScaledEq5 : (fun c => galoisTwistPhase M 1 c * thetaConstant M τ (Equiv.refl _ c)) =
        hyMem • (i ∘ y) := by
      funext c
      rw [hLevelOne, one_mul, Equiv.refl_apply, hyProp]
    have hIdentity := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((hScaled8 g M hM 1).2.1 c).symm) τ hyMem hτ hKerEq10 hScaledEq5
    rw [hLevelOne] at hIdentity
    exact hB τ hτ L i y hyMem hyProp hζ F ρ hρ m₀ hIdentity
  · intro s
    obtain ⟨k, hk, hkEq⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', hKerEq10, hScaledEq5⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk hkEq σ hσ
    exact ⟨τ', σ, galoisTwistPhase M k, κ, hτ', (hScaled8 g M hM k).1, hKerEq10, hScaledEq5,
      H s k hk hkEq σ hσ τ' κ hτ' hKerEq10 hScaledEq5⟩

end ArithmeticCore.AbelianHeights2
