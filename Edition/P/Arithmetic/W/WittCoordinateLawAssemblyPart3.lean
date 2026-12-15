/- Reading edition
Combines the available Witt coordinate results into a single conjunction of laws used in
subsequent degree compatibility arguments.
-/

import P.Arithmetic.A.AssemblyOfWittCoordinateLawsPart2
import P.Arithmetic.S.SingleCoordinateBoxShiftBoundPart2
import P.Arithmetic.P.ProductBoxApproximationTransportPart3
import P.Arithmetic.E.EntropyOfModularApproximationDifferencesPart2
import P.Arithmetic.I.IndependentBoxShiftProfileBoundPart2
import P.Arithmetic.D.DisjointUniformBoxSamplingPart2
import P.Arithmetic.U.UniformModularApproximationCouplingsPart2
import P.Arithmetic.M.ModularApproximationTransformationsPart2
import P.Arithmetic.R.RenamingCouplingsFromTotalVariationPart2
import P.Arithmetic.R.RenamingPreservesDisagreementPart3
import P.Arithmetic.R.RationalRestrictionsFromTargetApproximationPart2
import P.Arithmetic.D.DisagreementAndApproximationBoundsPart2

namespace ArithmeticCore.E

theorem witt_coordinate_laws : wittCoordinateLaws :=
  assemble_witt_coordinate_laws ArithmeticCore.E.CoordIndex.box_approx_restrict
    ArithmeticCore.E.CoordIndex.box_approx_marginal
    ArithmeticCore.E.CoordIndex.box_approx_rename
    ArithmeticCore.E.CoordIndex.box_approx_of_disagreement
    ArithmeticCore.E.CoordIndex.disagreement_map
    ArithmeticCore.E.CoordIndex.tail_prob_le_box_approx_error
    ArithmeticCore.E.CoordIndex.box_approx_coordinate_shift
    ArithmeticCore.E.CoordIndex.exists_disjoint_box_family
    ArithmeticCore.E.CoordIndex.box_approx_extend_shifted_family
    ArithmeticCore.E.CoordIndex.disagreement_rename
    ArithmeticCore.E.CoordIndex.exists_adapted_renaming_on
    ArithmeticCore.E.CoordIndex.exists_adapted_renaming
    ArithmeticCore.E.CoordIndex.exists_sample_renaming
    ArithmeticCore.E.CoordIndex.ratRestricts_of_target_approx
    ArithmeticCore.E.CoordIndex.exists_uniform_modular_coupling
    ArithmeticCore.E.CoordIndex.exists_disjoint_modular_coupling
    ArithmeticCore.E.CoordIndex.hComparison6
    ArithmeticCore.E.CoordIndex.hFib
    ArithmeticCore.E.CoordIndex.hMain8
    ArithmeticCore.E.CoordIndex.mod_approx_transvection
    ArithmeticCore.E.CoordIndex.mod_approx_transvection_inverse
    ArithmeticCore.E.CoordIndex.modular_coupling_diff_entropy_le
    ArithmeticCore.E.CoordIndex.disagreement_symm
    ArithmeticCore.E.CoordIndex.disagreement_triangle
    ArithmeticCore.E.CoordIndex.mod_approx_mono2
    ArithmeticCore.E.CoordIndex.mod_approx_restrict2
    ArithmeticCore.E.CoordIndex.exists_renaming_of_common_target

end ArithmeticCore.E
