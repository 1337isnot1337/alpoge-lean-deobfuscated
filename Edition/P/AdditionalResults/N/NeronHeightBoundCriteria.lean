/- Reading edition
Combines a dual height estimate, semistable comparison and base change to establish
monotonicity and sufficient conditions for an abelian variety height bound.
-/

import P.Heights.H.HeightCriterionAssembly
set_option autoImplicit false

theorem CanonicalHeights2.P.height_bound_of_neron_criteria (lb : ArithmeticCore.AbelianHeights2.Neron2.faltingsHeightLeFormBound) (hSemistable2 : ArithmeticCore.AbelianHeights2.Semistable2.ModelDegreeBoundCriterion) (quarterMin : ArithmeticCore.AbelianHeights2.Neron2.abelianBaseChangeExists) : CanonicalHeights2.ImportedHeightBoundCriterion :=
  reducesTo.heightCriterion_of_inputs lb hSemistable2 quarterMin
