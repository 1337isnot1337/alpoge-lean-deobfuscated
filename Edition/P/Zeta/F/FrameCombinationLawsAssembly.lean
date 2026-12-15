/- Reading edition
Assembles previously established component results to show that a frame combination
admitting coordinate transport satisfies the full pullback, additivity and base laws.
-/

module

public import P.Zeta.P.PrincipalUnitAndCombinationAssembly
public import P.Zeta.F.FrameLinearityOfTransport
public import P.Zeta.F.FrameGramFormulaOfTransport
public import P.Zeta.R.RowRestrictionOfTransport
public import P.Zeta.G.GaussianLimitsOfTransport
public import P.Zeta.L.LeftInvarianceOfTransportProof
public import P.Zeta.T.TeichmullerDiagonalOfTransport
public import P.Zeta.T.TeichmullerShearInvarianceProof
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import P.Zeta.D.DiagonalUnitRowInvarianceProof
public import P.Zeta.S.ShearBaseFromUnitInvariance
public import P.Zeta.C.CoordinateShiftViaRowShears

@[expose] public section

namespace ZetaTheory.WittFrameConstruction
open WittCoordinates2.WittVectors

theorem combination_laws_of_frame_transport : CombinationLawsOfFrameTransport :=
  frame_combination_laws_of_shear_base_data frame_linearity_of_transport frame_gram_formula_of_transport subframe_restriction_of_transport gaussian_limits_of_transport frame_left_invariance_of_base_invariance teichmuller_diagonal_base_of_transport teichmuller_shear_base_of_transport principal_diagonal_base_of_teichmuller_shears unit_row_scaling_of_diagonal_base
    shear_base_of_unit_row_scaling frame_row_shear_of_shear_base

end ZetaTheory.WittFrameConstruction
