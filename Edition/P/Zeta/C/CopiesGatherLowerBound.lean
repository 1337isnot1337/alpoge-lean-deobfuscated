/- Reading edition
Bounds the pairing of gathered copy elements with the scaled shifted-copy embedding from
below by the scaled squared norm minus an inverse-power error term under the
band-approximant hypothesis.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopiesGatherZeroFirstMoment
public import P.Zeta.C.CopiesGatherGramLowerBound
public import P.Zeta.P.PolarFirstMomentAndGramCentering

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem copies_gather_pairing_ge_sq_norm (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm2 F.cutAtSix ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.cutAtSix (E.embedScaled (shiftCopiesGather F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := AuxiliaryBounds12.copies_gather_first_moment_eq_zero (L := L)
  obtain ⟨c₂, h₂⟩ := AuxiliaryBounds12.copies_gather_gram_ge_sq_norm hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.stageFactor.inner_le_busemann F.cutAtSix (E.A • shiftCopiesGather F)).1
  rw [Auxiliary28.InitialBound.PolarCentering.gram_centered_eq_of_firstMoment_zero E.w.toExt hm, inner_smul_right2] at key
  exact hi.trans key

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
