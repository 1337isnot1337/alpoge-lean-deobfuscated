/- Reading edition
Combines a decomposition hypothesis for a finite family of valued elements with weight
data to derive a weight bound for each indexed element, extracting witnesses from the
supplied orbit statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem weight_bound_of_orbit_data : TraceCharpolyIntegralStep := by
  intro _ hO _ L Ω F _ _ _ _ _ b hb z fin ι _ v hValuation a ha i
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb z ι v i fin hValuation
  set w := (v i).comap (algebraMap Ω⟮z⟯ F)
  have le : ∀ (r : Fin d → Ω⟮z⟯) j, w (r j) ≤ supValuation3 v (∑ j, r j • e j) := fun r j =>
    on r ▸ Finset.le_sup (f := fun j => w (r j)) (Finset.mem_univ j)
  have e1 : ∀ l j, v l (e j) ≤ 1 := fun l j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (le_supValuation2 _ _ l).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  let B : Basis (Fin d) Ω⟮z⟯ F := Basis.mk (Fintype.linearIndependent_iff.2 fun r hr j => w.zero_iff.1
    (nonpos_iff_eq_zero.1 ((le r j).trans (supValuation_le_iff.2 fun l => by simp [hr])))) hs.ge
  have hB : ∀ j, e j = B j := fun j => (Basis.mk_apply _ _ j).symm
  have hMatrixEntryLeOne : ∀ l j, w (Algebra.leftMulMatrix B a l j) ≤ 1 := fun l j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    refine (le _ l).trans (supValuation_le_iff.2 fun m => ?_)
    simp only [hB] at e1 ⊢
    rw [B.sum_repr, map_mul]
    exact mul_le_one' (ha m) (e1 m j)
  refine ⟨?_, fun k => ?_⟩
  · rw [Algebra.trace_eq_matrix_trace B]
    exact w.map_sum_le fun j _ => hMatrixEntryLeOne j j
  · let m : Matrix (Fin d) (Fin d) w.integer := fun l j => ⟨_, hMatrixEntryLeOne l j⟩
    have : (LinearMap.mulLeft Ω⟮z⟯ a).charpoly = m.charpoly.map w.integer.subtype := by
      rw [← Matrix.charpoly_map, ← LinearMap.charpoly_toMatrix _ B]
      rfl
    rw [this, coeff_map]
    exact (m.charpoly.coeff k).2

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
