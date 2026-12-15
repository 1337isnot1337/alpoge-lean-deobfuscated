/- Reading edition
Computes valuations and indicator pairings for the companion filtration obtained by
projecting onto an interval of the lattice, expressing them as differences of pairings at
the interval endpoints.
-/

module

public import P.Filtrations.C.CellSplitCriteriaForOppositePairs
public import P.Filtrations.V.ValuationPreservingLatticeMapTransfer

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_interval_projection (T : Icc b a) (U : L) :
    val (T ⊓ intervalProjection b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ intervalProjection b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := ValuedLattice.val_sup_add_val_inf2 (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [CompleteValuedLattice.val_Icc, hT]
  linarith

theorem gram_indicator_interval_filtration (T : Icc b a) (x : Filtration2 L) :
    pairing2 (indicator2 T) (upper_companion b a x) = pairing2 (indicator2 T.1) x - pairing2 (indicator2 b) x := by
  rw [inner_indicator_eq_integral, inner_indicator_eq_integral, inner_indicator_eq_integral,
    ← integral_sub (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _)]
  congr 1
  ext c
  have hs : (upper_companion b a x).step c = intervalProjection b a (x.step c) := by
    unfold Filtration2.upper_companion
    exact Filtration2.step_map_bounded _ _ _ _ _ _ _
  rw [hs, val_inf_interval_projection, CompleteValuedLattice.val_Icc]
  split_ifs <;> ring

theorem degree_restrict (x : Filtration2 L) : (upper_companion b a x).mean2 = pairing2 (indicator2 a) x - pairing2 (indicator2 b) x := by
  rw [← inner_indicator_top, gram_indicator_interval_filtration]
  rfl

variable {x x' : Filtration2 L}

end Icc

end AuxiliaryTheory.Filtration2.FiltrationGeometry
