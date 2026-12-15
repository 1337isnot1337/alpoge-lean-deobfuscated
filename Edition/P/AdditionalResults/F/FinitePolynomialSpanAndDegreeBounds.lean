/- Reading edition
Uses finite generation to select a finite subset spanning the same polynomial submodule
and applies the slot degree growth estimates.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.H.HomogeneousIdealPowerBound
import P.Arithmetic.N.NoetherNormalizationByGenericShifts
import P.Arithmetic.A.AlgebraicDependenceDegreeBound
import P.Arithmetic.E.EffectiveNullstellensatzViaNormalization
set_option autoImplicit false
open MvPolynomial ArithmeticCore.HeightGrowth in
theorem CanonicalHeights2.P.finite_span_of_slot_degree_bounds (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) : CanonicalHeights2.EffectiveHomogeneousNullstellensatz := by
  intro ι _ R S hι hS hz
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι CanonicalHeights2.Q) S).1 (IsNoetherian.noetherian _)
  choose h d e using fun i => nullstellensatz_from_dependence_holds noether_normalization_holds algebraic_dependence_degree CanonicalHeights2.Q ι (Option s) (R + 1) (fun o => o.elim (X i - 1) Subtype.val) (by
      rintro (_ | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le (by omega)))
      · obtain ⟨e, l, p⟩ := hS _ (s1 P.2)
        exact p.totalDegree_le.trans (by omega)) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := CanonicalHeights2.Q) (K := AlgebraicClosure CanonicalHeights2.Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z none
      rw [hz x fun P a => (Submodule.span_le (p := RingHom.ker (eval x))).2 (fun Q c => z (some ⟨Q, c⟩)) (s2.le (Submodule.subset_span a))] at this
      simp at this
  refine ⟨_, (CanonicalHeights2.P.HomogeneousIdealPowerBound.ideal_power_bound_le_tower_factorial hι (show R + 5 ≤ R + 65536 by omega)).trans (slot_degree_growth_bounds.2.2.1 0 R _ (slot_degree_growth_bounds.2.1 0 R)),
    CanonicalHeights2.P.HomogeneousIdealPowerBound.all fun i => CanonicalHeights2.P.HomogeneousIdealPowerBound.scale2 (fun P m => (hS P m).imp fun _ q => q.2) (d i none) ?_⟩
  have := e i
  rw [Fintype.sum_option] at this
  exact (sub_eq_of_eq_add' this.symm).symm.subst (motive := (· ∈ Ideal.span S)) (Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (s1 P.2)))
