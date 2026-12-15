/- Reading edition
Upper-bounds the sum of pairings of the partition-augmented target and an opposite element
that cancels on relevant stabilizer-fixed elements by the target pairing plus half an
inverse-power error.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.H.HeightTransferSiteReductionLaws

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2.OppositeUpperBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sup2 (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
    ∀ u' : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u' → Filtration2.IsOpposite (partitionValue E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, Invariant2 F.X.V y → Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, InFixedPolar y → Invariant2 F.X.baseCoord7 y → Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' y) →
      E.S.b (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) + E.S.b u' (E.S.nu2 F.digitPartitionSum) ≤
        E.S.b F.gatheredWeight (E.S.nu2 F.digitPartitionSum) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ hAssump
  have := E.w.isDense
  have hLocV : Loc F.X.V := F.X.exists_uniform_multiplier_of_lifts.1.comp (fun t => t.2.1)
  have hMemRange : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W F.X.V) := ⟨_, partitionPath_isAdapted hLocV, rfl⟩
  have hXNondeg6 : Uniform2 F.X.baseCoord7 := Locality.nondegenerate_fst_of_pair F.X.exists_uniform_multiplier_of_lifts
  have hFAux := F.sizeParams
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨hFAux.1, hFAux.2.1, E.g, E.width_params_exist, E.hAdmit, hFAux.2.2.2.1⟩
  have hJacobian : InFixedPolar F.gatheredWeight := E.ℛ.outputNode F.X.baseCoord7 hParams hFAux.2.2.2.2 hXNondeg6
  have hFixed19 : Invariant2 F.X.baseCoord7 F.gatheredWeight := E.ℛ.fix F.X.baseCoord7 hParams hFAux.2.2.2.2 hXNondeg6
  have hCancelsCert : Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' F.gatheredWeight := hAssump _ hJacobian hFixed19
  have hCancelsSelf : Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' (partitionValue E.w.W F.X.V) := hO.compatible_left
  have hCancelsSum : Filtration2.CancelsOnSteps u' (partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) := (hO.compatible_box hCancelsCert hCancelsSelf).symm
  have hSumZero : (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V).mean2 = 0 := by
    rw [Filtration2.degree_box, hJacobian.mean2, (polar_partitionElement hLocV).mean2, add_zero]
  have hvol : E.S.volume3 (E.S.nu2 F.digitPartitionSum) = 0 := (E.S.stageFactor.center_properties F.digitPartitionSum F.digitPartitionSum).2.1
  have hs := ImportedHeightTransferSite.b_add_le_b_boxAdd_of_cancels E.S hu' hMemRange hO.symm hCancelsSum hSumZero _ hvol
  rw [hO.box_opposite_cancel hCancelsCert] at hs
  have hZPos : 0 < E.Z := by linarith [E.hundred_le]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.betaPos
    positivity
  linarith

end ZetaTheory.ZeroDensityData2.DescentStep2.OppositeUpperBound

end
