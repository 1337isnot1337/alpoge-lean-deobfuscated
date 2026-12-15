/- Reading edition
Computes the adelic sum of logarithmic local heights of one element and combines it with
the product formula to bound a tuple height by its size times a componentwise bound.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem exists_ext_supporting_finset (hp : TangentFrame.PlaceProperties) (Z : Finset Qbar) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E Qbar) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, IsInBaseField E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem log_max_one_i_sup_le_sum {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem log_max_one_sum_eq_height (hp : TangentFrame.PlaceProperties) {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E) {c : Qbar}
    (hc : IsInBaseField E c) : HasFinitePlaceSupport T (fun v => Real.log (max 1 (v c))) ∧
      T.total_layout_size_le (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [HasFinitePlaceSupport] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem height_tuple_le_card_mul : CoordinateHeightBoundOfPlaceSums := by
  intro hp hStrat κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, hTSpec⟩ := exists_ext_supporting_finset hp (Finset.univ.image a)
  have hi (t) : IsInBaseField E (a t) := hTSpec _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := hStrat E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : HasFinitePlaceSupport T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨hScaled, hCapacity⟩ := s2 κ _ fun t => (log_max_one_sum_eq_height hp T (hi t)).1
  have := (s1 _ _ a1 hScaled).2.2 0 (fun v => by simpa using log_max_one_i_sup_le_sum _) fun v => log_max_one_i_sup_le_sum _
  rw [a2, hCapacity, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (log_max_one_sum_eq_height hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
