/- Reading edition
Specializes a finite place identity to show that the logarithmic supremum sum for a
nonzero tuple scales by the field extension degree.
-/

module
public import P.Arithmetic.C.CenteredHeightAndPlaceSumStatementsPart2
public import P.Arithmetic.F.FinitePlaceHeightBaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm

open NumberField

theorem finite_place_sum_extension : finitePlaceSumExtension := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    ArithmeticCore.UniformDegreeBound2.FinitePlaceSumBaseChange.finsum_finitePlace_base_change (K := F) (L := L) x hx

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
