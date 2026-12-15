/- Reading edition
Shows that pairing any gathered U term with itself gives an admissible pair of gathered
elements sharing the same nondegenerate input.
-/

module

public import P.Zeta.G.GatheredUTails
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Zeta.N.NondegenerateFamilyProjection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem gathered_u_term_self_mem (E : ZeroDensityData2 L) (F : E.DescentStepData) (j : ℕ) (hj : j < F.S.r) :
    (gatheredUTerm F j, gatheredUTerm F j) ∈ gatheredPairSet E.ℛ E.g := by
  have h := F.X.exists_uniform_multiplier_of_lifts
  have h1 := Locality.nondegenerate_snd_of_pair h
  have h2 := Locality.nondegenerate_snd_of_pair h1
  have hU : Uniform2 fun ω => F.X.U ω := Locality.nondegenerate_snd_of_pair h2
  have hIndepU : Uniform2 fun ω => F.X.U ω ⟨j, hj⟩ := GridApproximation.BinomialConeFamilies.nondegenerate_coord12 hU ⟨j, hj⟩
  refine ⟨F.m', F.S.sizeBound3, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, Auxiliary28.AdjacentStep.profile_on_grid F j, Auxiliary28.AdjacentStep.profile_on_grid F j, F.hUpperAdmissible, hIndepU, ?_⟩
  rw [gatheredUTerm, dif_pos hj]

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms

end
