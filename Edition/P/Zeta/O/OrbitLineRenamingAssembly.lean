/- Reading edition
Assembles previously established component results to prove that orbit lines are
compatible with renaming group elements matching generator actions on coordinate labels.
-/

module

public import P.Zeta.R.RenamingCompatibilityAssembly
public import P.Zeta.T.TeichmullerExpansionProof
public import P.Zeta.C.CoordinateFiltrationRenamingProof
public import P.Zeta.S.SwappedLineLawProof
public import P.Zeta.S.SwapGeneratorConstruction
public import P.Zeta.L.LiftedActionBasicPropertiesProof
public import P.Zeta.F.FreshCoordinateFixedByRenaming
public import P.Zeta.B.BasisLinesSupportedProof
public import P.Zeta.R.RenamingLineCompatibilityProof
public import P.Zeta.S.SupportedWordApproximationProof
public import P.Zeta.S.SwapRenamingWordCompatibilityProof
public import P.Zeta.R.RenamingOrbitPointCompatibilityProof
public import P.Zeta.S.SupportedStepCancellationProof
public import P.Zeta.R.RenamingPreservesStepsProof
public import P.Zeta.S.ShiftedLineCancellationProof

@[expose] public section

namespace ZetaTheory.WittFrameConstruction
open WittCoordinates2 WittCoordinates2.ProjectiveLineIndex

theorem renaming_line_compatibility2 : RenamingLineCompatibility2 :=
  renaming_line_compatibility_of_swap_laws swapped_line_law exists_swap_generator lifted_generator_action_laws fresh_coordinate_fixed_by_renaming basis_lines_supported primitive_linear_combo_renaming (supported_word_approximation_of_digits exists_teichmuller_expansion_mod_pow)
    swap_renaming_word_compatibility orbit_point_renaming_of_approximation coordinate_hyperplane_value_and_support supported_step_cancellation renaming_preserves_steps shifted_line_cancellation

end ZetaTheory.WittFrameConstruction
