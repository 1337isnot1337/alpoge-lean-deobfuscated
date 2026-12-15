/- Reading edition
Bounds the measure of an existential event over a finite index type by the sum of the
individual event measures.
-/

module

public import P.ZeroEstimates.M.MixedRadixTupleRepackingAndRenaming

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.LiftCarry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem measure_exists_le_sum {κ : Type} [Fintype κ] (A : κ → SampleDomain → Prop) :
    prob (fun ω => ∃ j, A j ω) ≤ ∑ j, prob (A j) := by
  unfold prob
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end ZeroEstimates.Field.LiftCarry
