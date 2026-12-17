/- Reading edition
Proves `placeEnumerationStatement`. It takes degree data from `hSpec.functionDegree`, the
saturated lift from `o.point_bound_inputs.saturated_of_lift_base`, and finiteness from
`bounded_coeffs_det_ne_zero_finite`. It covers the finite set by zero sets indexed by `Fin s × Fin
s × Fin (L + 1)`. Each zero set has card at most `indexWeight X`. It enumerates the finite set
with `fin.toFinset.equivFin.symm`.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements
import P.SurfaceInequalities.F.FiniteBoundedNonsingularCoefficients

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

theorem place_enumeration_statement_holds : placeEnumerationStatement := by
  intro o hSpec k K _ _ _ _ X s b hb L
  have pd := hSpec.functionDegree k K
  have cl := o.point_bound_inputs.saturated_of_lift_base
  have fin := bounded_coeffs_det_ne_zero_finite cl o.val.exists_order_set_card_eq_finrank hb L
  have h (c : k) := pd.zeros _ (sub_ne_zero.mpr (frame_coordinate_ne_algebraMap X c))
  have le (c : k) : (h c).1.toFinset.card ≤ indexWeight X := by
    rw [← Set.ncard_eq_toFinset_card _ (h c).1]
    refine (h c).2.1.trans ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact (pd.add _ _).trans (by rw [pd.const, (pd.rank _ (frame_coordinate_ne_algebraMap X)).1]; rfl)
  refine ⟨fin.toFinset.card, ?_, fun i => fin.toFinset.equivFin.symm i, ?_⟩
  · refine le_trans (Finset.card_le_card (t := Finset.univ.biUnion fun t : Fin s × Fin s × Fin (L + 1) =>
      (h (b t.1 + (t.2.2 : ℕ) * (b t.2.1 - b t.1))).1.toFinset) fun y hy => ?_) ?_
    · obtain ⟨h1, -, i, j, l, hl, h2⟩ := fin.mem_toFinset.mp hy
      exact Finset.mem_biUnion.mpr ⟨(i, j, ⟨l, by omega⟩), Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr (h2 ▸ cl.valMul k K y _ h1)⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => le _).trans (by simp [mul_assoc])
  · ext y
    exact ⟨fun ⟨i, e⟩ => e ▸ fin.mem_toFinset.mp (fin.toFinset.equivFin.symm i).2,
      fun hy => ⟨fin.toFinset.equivFin ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩⟩

end ArithmeticCore.Vojta
