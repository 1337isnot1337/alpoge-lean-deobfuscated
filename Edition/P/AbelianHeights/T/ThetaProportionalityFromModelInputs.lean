/- Reading edition
Proves theta constants are proportional to algebraic coordinates with a nonzero factor,
combining norm formulas, restriction bounds and a sup-norm lower bound that rules out a
zero factor.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private lemma exists_scalar_relating_multiples {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' baseForm3 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • baseForm3) (h' : ω' = algebraMap L E a' • baseForm3) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma theta_scalar_ne_zero_of_lower_bound {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : ThetaCharacteristic g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {scale31 : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hThetaEq17 : thetaConstant M τ = scale31 • (i ∘ y))
    (hThetaLower8 : b₀ ≤ (⨆ c, ‖thetaConstant M τ c‖) ^ 4 * (τ.map Complex.im).det) : scale31 ≠ 0 := by
  rintro rfl
  rw [hThetaEq17] at hThetaLower8
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at hThetaLower8
  norm_num at hThetaLower8
  linarith

theorem theta_proportionality_of_model_inputs : thetaProportionalityOfModelInputs := by
  intro hBaseAux hNF hAux hTS hTR g
  obtain ⟨M₁, hM₁, hM1Spec⟩ := hNF g
  obtain ⟨M₂, hM₂, hRestrictionBound⟩ := hAux g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hMPrim τ hτ L _ _ i y hySpec hζ hRootSpec F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, hThetaLower8, hconst, -, hsep⟩ :=
    hRestrictionBound M hM (dvd_trans (dvd_mul_left M₂ M₁) hMPrim)
  obtain ⟨m₀, hm₀⟩ := hM1Spec M hM (dvd_trans (dvd_mul_right M₁ M₂) hMPrim) τ hτ L i y hySpec hζ F ρ
    hcone
  obtain ⟨scale31, hThetaEq17⟩ := hySpec
  have hε : galoisTwistPhase (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have hKer : RingHom.ker ρ = thetaRelationIdeal2 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have hm0 := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ scale31 hτ (by rw [hε]; exact hKer)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun hThetaEq17 c)
  rw [hε] at hm0
  have hKappaNe : scale31 ≠ 0 := theta_scalar_ne_zero_of_lower_bound hb₀ hThetaEq17 (hThetaLower8 τ hτ)
  have hc₀ : scale31 ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hKappaNe) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : ThetaCharacteristic g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have hSep := hsep τ hτ L i y ⟨scale31, hThetaEq17⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm hKer
  have hconst' := hconst τ hτ L i y ⟨scale31, hThetaEq17⟩ hζ hRootSpec F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm hKer
  obtain ⟨a, ha, haSpec⟩ :=
    hBaseAux g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm hKer hSep hconst' hc₀
      hm0 hm
  obtain ⟨a', ha', haPrimeSpec⟩ :=
    hBaseAux g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm hKer hSep hconst' hc₀
      hm0 hm'
  exact exists_scalar_relating_multiples ha ha' haSpec haPrimeSpec

end ArithmeticCore.AbelianHeights2
