/- Reading edition
Lower-bounds the Busemann value of the split profile tower plus its complement by the
Busemann value of the split tower plus the base-complement Gram inner product minus an
inverse-power error.
-/

module
public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.C.ComplementSplitMassDefectZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem busemann_split_add_gram_complement_le (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      ∀ {m : ℕ} (C : SampleDomain → Fin m), Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      determinedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.nu2 (splitProfileTower F)) + pairing2 F.B (complementTowerSum F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.nu2 (splitProfileTower F ⊞₂ complementTowerSum F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC hExtraCondition => ?_⟩
  have hStageFactorEstimate := ZeroEstimates.pairing_box_lower_bound_of_defect E.S.stageFactor (firstMoment_B F) (firstMoment_splitProfileTower F) (firstMoment_complementTowerSum F C (hU.1.of_determined fun ω ω' e => congrArg Prod.snd e))
  rw [sectionMassDefect_complement_split F C hU hC hExtraCondition, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at hStageFactorEstimate
  have hZPos : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.betaPos.le (inv_nonneg.2 (pow_nonneg hZPos.le k))
  exact le_trans (sub_le_self _ hε) hStageFactorEstimate

end ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds

end
