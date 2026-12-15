/- Reading edition
Uses nonvanishing of each theta function to show coordinate variables have nonzero image
under the theta specialization, then derives the reduction on ratios of theta coordinates.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private lemma specialization_X_ne_zero (hθ : thetaFunctionNonvanishing) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
    (hρ : isThetaRealization L i τ M F ρ) (d : ThetaCharacteristic g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ thetaRelationIdeal L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have hZeroTerm := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at hZeroTerm
  exact hz (congrFun hZeroTerm z)

theorem theta_coordinate_nonvanishing : thetaCoordinateNonvanishingReduction := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have hVal2 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (zeroCharacteristic hM)) = 0 at hVal2
  rcases div_eq_zero_iff.mp hVal2 with hc | h0
  · exact specialization_X_ne_zero hθ hτ hρ c hc
  · exact specialization_X_ne_zero hθ hτ hρ _ h0

end ArithmeticCore.AbelianHeights2
