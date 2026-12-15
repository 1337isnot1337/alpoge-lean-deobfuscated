/- Reading edition
Combines the reduction and height-relation lemmas with an imported bounds hypothesis to
establish the uniform points statement for heights over valuation subrings.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.V.ValuationHeightRelationDivisors

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightLowerBound
open MvPolynomial

theorem uniform_points_of_bounds (hUniform19 : UniformBounds2.adaptedBasisProperties) : UniformPoints2.chartPlacesAreGauss := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨hLeft, hRight, u, i, d, hu⟩
  have o := (hUniform19 k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [hScale8, coeff_map]
    exact rowSchedule o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top hUniform19 fg x1 tb e hLeft hRight d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (hScale8 y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((hScale8 y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end UniformPoints2.HeightLowerBound
