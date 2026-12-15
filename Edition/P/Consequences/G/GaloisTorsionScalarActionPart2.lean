/- Reading edition
Combines Weierstrass parametrisations and a complex multiplication endomorphism to show
that an automorphism fixing ω and β1 acts on a p-torsion basis as scalar multiplication,
under nondegeneracy assumptions.
-/

module
public import P.Consequences.I.IsogenyMultipliersAndTorsionMatricesPart2
public import P.Consequences.C.CentralizersOfTwoByTwoMatricesPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem galois_torsion_action_scalar_of_cm (hF : WeierstrassPFiberDescription) (hL₁ : IsCompatiblePeriodPair W₁ L₁)
    (hL₂ : IsCompatiblePeriodPair W₂ L₂) (he₁ : IsFullTorsionBasis W₁ p e₁)
    (he₂ : IsFullTorsionBasis W₂ p e₂) {ω : ℂ} (hRootSpec6 : ω ∈ multiplierSubgroup L₁ L₁)
    {omegaEnd : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (hMultiplierSpec : ∀ z, omegaEnd (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, torsionHomMatrix e₁ e₁ omegaEnd ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ multiplierSubgroup L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hNondegenerate3 : ∀ z, Ψ₁ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, torsionHomMatrix e₁ e₂ Ψ₁ ≠ a • 1 + b • torsionHomMatrix e₁ e₁ omegaEnd)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      mapAffinePointTo (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (hFixOmega : τ ω = ω) (hFixBetaOne : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, mapAffinePointTo (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have hOmegaEndPoint : ∀ z, omegaEnd (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₁ L₁ (τ ω * z) := by
    simpa only [hFixOmega] using hMultiplierSpec
  have hPsiOnePoint : ∀ z, Ψ₁ (weierstrassPoint W₁ L₁ z) = weierstrassPoint W₂ L₂ (τ β₁ * z) := by
    simpa only [hFixBetaOne] using hNondegenerate3
  have hRatio := torsion_matrix_conj_commutes hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) hRootSpec6 hMultiplierSpec hOmegaEndPoint
  have hProduct5 := torsion_matrix_conj_commutes hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ hNondegenerate3 hPsiOnePoint
  obtain ⟨c, hc⟩ := scalar_of_commute_outside_span hN hRatio.symm hProduct5.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← torsion_matrix_apply2 he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end ArithmeticResults
