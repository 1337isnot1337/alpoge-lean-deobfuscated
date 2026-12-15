/- Reading edition
Instantiates the general discriminant estimate at specific slot degrees and derives two
further statements from global height properties and from multiplicative product relations
at a fixed level.
-/

import P.SpecialSubvarieties.D.DiscriminantBoundFromExpansion
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework
import P.SpecialSubvarieties.E.ExplicitPeriodRatioHeightBounds

set_option autoImplicit false

namespace ZilberPink3.G
open Siegel2 GrowthBounds GrowthBounds.G

theorem discriminant_bound_twenty (p1 : FrobeniusProjectiveFiltration.hMulBound6) : H.LinearFormsHeightBound (slotDegree 20) :=
  discriminant_bound_of_estimate p1 (ArithmeticCore.PointBounds2.quotient_reduction_holds ArithmeticCore.NumberFields.Constants2.heightScale_properties_hold _ ArithmeticCore.PointBounds2.explicit_tangent_and_radical_bounds) fun Z hZ => by
    have e : ∀ x, StatementData.expTower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) hZ
    beta_reduce
    rw [e]
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem bound_of_global_sections (h0 : MixedShimura2.Special2.GlobalSections2) : H.ThetaNullHeightBound2 := fun g M l R f =>
  have hM : M ≤ R := (le_E 95 M).trans f.1
  (PeriodRatioHeights.explicit_ratio_height_bound h0 (l.large_level.mono hM) f.2 l.1 hM (l.dvd_of_le (N.heightLevel_pos _ g)
    (up (auxFunction_le_E_four towerBounded_heightBound_size (logT.hundred_le_lam g) (Nat.le_add_right _ _) (error_bound_of_large (logT.hundred_le_lam g)))))).mono (up le_rfl)

theorem product_relation_of_torsion (h : MixedShimura2.Special2.torsionProductRelations 7) : H.InvariantCoordinateProductMemField := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end ZilberPink3.G
