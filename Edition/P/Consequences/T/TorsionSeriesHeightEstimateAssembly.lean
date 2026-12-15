/- Reading edition
Combines a formal torsion series condition with a height bound and an auxiliary existence
hypothesis to derive the required estimate for torsion data.
-/

module
public import P.Consequences.S.SpecialJTorsionInvariantExpansion

@[expose] public section

namespace ArithmeticResults

open PowerSeries

theorem torsion_estimate_of_series_and_height : AdaptedExpansionOfSlopeAndLift := by
  intro hPeriod hHeightBound hLocalInput9 K _ _ p j₀ a b l θ T x₁ xLower hp hFifth hπ hT h₁ hₗ hMeasure
  obtain ⟨φ, hφ⟩ := hPeriod K p j₀ a b l θ T x₁ xLower hp hFifth hπ hT h₁ hₗ hMeasure
  exact ⟨coeff 1 φ, φ, hHeightBound K p j₀ a b l θ T x₁ xLower φ hp hFifth hπ hT h₁ hₗ hMeasure hφ,
    hLocalInput9 K p j₀ a b l θ T x₁ xLower φ hp hFifth hπ hT h₁ hₗ hMeasure hφ, hφ.2⟩

end ArithmeticResults
