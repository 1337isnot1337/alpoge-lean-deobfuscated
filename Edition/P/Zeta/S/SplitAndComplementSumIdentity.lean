/- Reading edition
Proves that adding the complementary box sum associated with an auxiliary finite map to
the split profile tower equals the augmented descent-step element under mutual
determination and nondegeneracy hypotheses.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.T.TelescopedPrefixTupleMatching

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem box_add_eq_of_mutual_determination {E : ZeroDensityData2 L} (F : E.DescentStepData) :
    ∀ {m : ℕ} (C : SampleDomain → Fin m), Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      determinedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      splitProfileTower F ⊞₂ complementTowerSum F C = augmentedDescentSum F := by
  intro m C hU hC hExtraCondition
  rw [TelescopedRecombination.split_box_complement_eq_telescoped F C hU hC hExtraCondition, TelescopedRecombination.augmentedDescentSum_eq_telescoped F]
  unfold coneSum
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [TelescopedRecombination.partition_splitPrefix_eq_targetPrefix F C hC hExtraCondition hj]

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
