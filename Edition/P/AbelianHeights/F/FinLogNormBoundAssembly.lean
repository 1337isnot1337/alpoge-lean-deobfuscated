/- Reading edition
Combines theta nonvanishing, chart and logarithmic lattice reductions into an upper bound
for finite logarithmic norms of regular forms, then adds eventual nonnegativity to obtain
finite support.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

theorem regular_form_bound_of_reductions (h₂ : thetaFunctionNonvanishing) (h₃ : thetaCoordinateNonvanishingReduction)
    (h₄ : valuationChartCoverReduction) (h₅ : regularFormChartExpansion) (h₆ : chartLogSpanReduction) (h₇ : finiteLogCoverReduction)
    (h₈ : ∀ g, @logLatticeOfFiniteCover g) (h₉ : ∀ g, @finLogNormBoundOfLogLattice g) : regularFormFinLogNormUpperBound := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem bound_and_finite_support_of_regular (hA : regularFormFinLogNormUpperBound) (h₁₀ : finLogNormEventuallyNonnegative)
    (h₁₁ : ∀ g, @finiteSupportOfFinLogNormBounds g) : finLogNormUpperBoundAndFiniteSupport := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end ArithmeticCore.AbelianHeights2
