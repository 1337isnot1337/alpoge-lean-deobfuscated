/- Reading edition
For each configuration of bounded size, the lifted point is close to the designated
comparison point and its measured volume vanishes exactly.
-/

module

public import P.Zeta.C.CopyAverageConcentration
public import P.Zeta.P.ProjectionInnerProductEstimates
public import P.Zeta.B.BarycenterProximityEstimate

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_lift_le_and_volume_zero (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.imageBarycenter F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.volume3 F.imageBarycenter = 0 :=
  Barycenter.dist_barycenter_le_and_volume_zero hH

end ZetaTheory.ZeroDensityData2

end
