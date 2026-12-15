/- Reading edition
Defines restriction of a signed table to a set of weights by indicator functions, proves
restriction preserves boundedness, and records measurability of the high, resonance and
remainder bands.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.MonomialConstruction2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {r n : ℕ}

def restrictTable (I : Set ℝ) (t : ProfileFamily r) : ProfileFamily r := fun i j => I.indicator (t i j)

theorem restrictTable_bounded {I : Set ℝ} (hI : MeasurableSet I) {t : ProfileFamily r} (ht : IsDecreasingTable n t) :
    IsDecreasingTable n (restrictTable I t) := by
  intro i
  obtain ⟨hm, ⟨uniformBound, hUniformBound⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨uniformBound, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => hUniformBound m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem measurableSet_highRange (a : ℝ) : MeasurableSet (highRange a) :=
  measurableSet_le measurable_const measurable_id

theorem measurableSet_resonanceBand {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (nearMultipleSet a B e) :=
  (hB.diff (measurableSet_highRange a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSet_remainderRange {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (remainderRange a lo B) :=
  ((measurableSet_highRange a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurableSet_resonanceBand hB e)).compl

end ZetaTheory.LayerDecomposition.MonomialConstruction2
