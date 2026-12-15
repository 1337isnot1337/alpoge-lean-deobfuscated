/- Reading edition
In a flat subcone, splits a sum indexed by an optional type, and by a doubly optional
type, into the distinguished terms combined with the sum over the remainder.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.ZeroDensityData2.ReductionCompat2
open AuxiliaryTheory MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X}

theorem sum_option_eq_box_split (h : FlatSubcone K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    coneSum Finset.univ u = u none ⊞₂ coneSum Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, finset_box_sum_insert_of_flat h hn (fun i _ => hu i),
    DigitPartitionGeometry.cone_sum_map h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem sum_option_option_eq_box_split (h : FlatSubcone K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    coneSum Finset.univ u = u none ⊞₂ u (some none) ⊞₂ coneSum Finset.univ fun z => u (some (some z)) := by
  rw [sum_option_eq_box_split h u hu, sum_option_eq_box_split h (fun a => u (some a)) (fun a => hu _),
    FlatSubcone.box_assoc2 h (hu _) (hu _) (ZeroEstimates.boxSum_mem h _ fun i _ => hu _)]

end ZetaTheory.ZeroDensityData2.ReductionCompat2

end
