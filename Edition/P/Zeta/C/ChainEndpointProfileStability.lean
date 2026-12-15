/- Reading edition
Derives inverse power stability for the level profile of a scheme occurring at the
prescribed endpoint of an admissible chain, assuming band approximation.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.T.TopModulusToProfileStability
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.Q.QuantitativeBandProfileApproximation
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem level_stability_of_chain_endpoint (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (f : DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.ImportedChain m r f →
      E.liftStable m r (E.Z ^ k)⁻¹ (E.weightLevelSet f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := profile_stability_of_top_stability (L := L) k
  obtain ⟨c₂, hT⟩ := BandProfile.profile_approx_of_band_approximant hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 hFAux hmn hr hch => ?_⟩
  exact hA E (ZeroDensityData2.withinBounds.mono (le_max_left _ _) hE) m r (E.weightLevelSet f) h1 hFAux hmn (BandProfile.boundedProfile_on_of_admissible E hch) hr
    (hT E (ZeroDensityData2.withinBounds.mono (le_max_right _ _) hE) m r f h1 hFAux hmn hr hch)

end ZetaTheory.ZeroDensityData2

end
