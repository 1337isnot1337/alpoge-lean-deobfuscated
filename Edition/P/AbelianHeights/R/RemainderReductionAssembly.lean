/- Reading edition
Combines a projection cone bound, a Witt filtration level bound, the vanishing offset
exception result and a height bound from linear forms to prove the remainder reduction
step.
-/

module
public import P.AbelianHeights.R.RemainderReductionStep
public import P.AbelianHeights.P.ProjectionConeSizeBound
public import P.AbelianHeights.W.WittLiftFiltrationBounds
public import P.AbelianHeights.V.VanishingOffsetException
public import P.AbelianHeights.L.LinearFormsHeightBound

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem remainderReductionStep_holds2 : GradedHeightReduction :=
  GradedHeightReduction.remainderReductionStep_holds projectionCone_bounded_holds witt_filtration_level_bound exceptional_of_vanishing_offset_holds heightBoundFromLinearForms_holds

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
