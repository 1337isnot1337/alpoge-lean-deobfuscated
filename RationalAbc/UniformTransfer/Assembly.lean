import RationalAbc.UniformTransfer.InputBounds
import RationalAbc.UniformTransfer.PointAdmissible
import RationalAbc.UniformTransfer.Relations
import RationalAbc.UniformTransfer.SubstitutionDescent
import RationalAbc.UniformTransfer.StageLift

/-!
# The pointwise transfer

All four estimates used by the pointwise transfer are proved:
`extended_input_bounds`, `extended_point_admissible`,
`extended_relations_vanish` and `vanishing_transfer`. The hypotheses of
`vanishing_transfer` are supplied by `stage_lift_holds` and
`substitution_descent`. `pointwise_transfer_holds` proves
`PointwiseTransfer` with no further hypotheses.
-/

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M39741 · lines 60–73
-- The stage lift in the form used by the descent.
theorem stage_lift_holds : StageLift := by
  intro ι κ φ _ _ _ n s k hn hι hκ hφ hnk hs Q₀ J z ρ u g τ γ hJ hC p _ i hi P hP
  exact stage_lift hn hι hκ hφ hnk hs hJ hC p hi hP

-- Project 11 · P.M20350 · lines 27–52
-- The stage lift and descent now discharge both inputs of the induction.
theorem vanishing_transfer_holds : VanishingTransfer :=
  vanishing_transfer stage_lift_holds substitution_descent

-- Project 11 · P.M00169 · lines 23–49
theorem pointwise_transfer_holds : PointwiseTransfer :=
  pointwise_transfer extended_input_bounds extended_point_admissible extended_relations_vanish
    vanishing_transfer_holds

end RationalAbcReading.UniformTransfer
