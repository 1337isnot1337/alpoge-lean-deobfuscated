/- Reading edition
Shows that integral chart rings lie in valuation subrings containing the integers and
normalized coordinate ratios, and reduces finite-place logarithmic bounds to a covering
statement.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Polynomial

variable {g M : ℕ}

private lemma mem_valuation_subring_of_is_integral_elem {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma integralChartRing_le_valuation {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (b : ThetaCharacteristic g M)
    (O : ValuationSubring (thetaFunctionField hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (thetaFunctionField hM ρ) a ∈ O)
    (hb : ∀ c, thetaRatio2 hM ρ c / thetaRatio2 hM ρ b ∈ O) :
    integralChartRing hM ρ b ≤ O.toSubring := by
  rw [integralChartRing, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact mem_valuation_subring_of_is_integral_elem _ O hO hx
  · exact hb c

theorem finite_log_cover_reduction : finiteLogCoverReduction := by
  intro hcover hSpan g
  obtain ⟨M₀, hM0, h⟩ := hSpan g
  refine ⟨M₀, hM0, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (ThetaCharacteristic g M)
  refine ⟨c, Fintype.card (ThetaCharacteristic g M), fun k => integralChartRing hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using integralChartRing_le_valuation hM ρ b O hO hb

end ArithmeticCore.AbelianHeights2
