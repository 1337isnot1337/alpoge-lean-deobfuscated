/- Reading edition
Shows that the box operation is associative on a flat subcone, that finite box sums stay
in the subcone, and that they split over disjoint unions and sum types.
-/

module
public import P.AuxiliaryBounds.T.ThresholdSplittingOfCones
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem box_assoc_of_flatSubcone (h : FlatSubcone 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := DigitPartitionGeometry.box_translation_interchange h hy hz hx h.zero
  rw [box_zero, box_zero] at h1
  rw [box_comm x (y ⊞₂ z), h1, box_comm y x]

theorem boxSum_mem_of_flatSubcone (h : FlatSubcone 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 := by
  unfold coneSum
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem boxSum_union_of_disjoint (h : FlatSubcone 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : coneSum (s ∪ t) u = coneSum s u ⊞₂ coneSum t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, finset_box_sum_insert_of_flat h hat (fun i _ => hu i), finset_box_sum_insert_of_flat h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact box_assoc_of_flatSubcone h (hu a) (boxSum_mem_of_flatSubcone h s hu) (boxSum_mem_of_flatSubcone h t hu)

theorem boxSum_univ_sum_split (h : FlatSubcone 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    coneSum Finset.univ u = coneSum Finset.univ (fun α => u (Sum.inl α)) ⊞₂ coneSum Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, boxSum_union_of_disjoint h hd hu, DigitPartitionGeometry.cone_sum_map h _ (fun i _ => hu _),
    DigitPartitionGeometry.cone_sum_map h _ (fun i _ => hu _)]
  rfl

end Flat

end ZeroEstimates
