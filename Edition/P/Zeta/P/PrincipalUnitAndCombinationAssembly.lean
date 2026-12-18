/- Reading edition
This module only assembles assumed inputs. `principal_diagonal_base_of_transport`
applies an assumed `PrincipalDiagonalBaseOfTeichmullerShears` to assumed transport,
gram, subframe, invariance, and Teichmuller inputs to obtain
`PrincipalDiagonalBaseOfTransport`. `frame_combination_laws_of_shear_base_data` passes
those inputs, the first result, and assumed unit-row and shear inputs to the imported
`frame_combination_laws_of_transport` to obtain `CombinationLawsOfFrameTransport`. No
law is proved from definitions in this module, and no principal-unit reduction occurs.
Warnings: `normal` binds `GaussianLimitsOfTransport`, not a normalization.
`shearMatrix` binds `FrameRowShearOfShearBase`. No matrix object appears here.
-/

module

public import P.Zeta.F.FrameTransportAndSymmetryAssembly
public import P.Zeta.T.TeichmullerShearAndPrincipalUnitLaws

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open ZetaTheory.WittFrameConstruction

theorem principal_diagonal_base_of_transport (frameLinearity : FrameLinearityOfTransport) (gram : FrameGramFormulaOfTransport) (sub : SubframeRestrictionOfTransport) (leftInvariance : FrameLeftInvarianceOfBaseInvariance)
    (teichmullerDiagonalBase : TeichmullerDiagonalBaseOfTransport) (teichmullerShearBase : TeichmullerShearBaseOfTransport) (one : PrincipalDiagonalBaseOfTeichmullerShears) : PrincipalDiagonalBaseOfTransport :=
  fun lim => one lim frameLinearity sub gram leftInvariance teichmullerDiagonalBase teichmullerShearBase

theorem frame_combination_laws_of_shear_base_data (frameLinearity : FrameLinearityOfTransport) (gram : FrameGramFormulaOfTransport) (sub : SubframeRestrictionOfTransport) (normal : GaussianLimitsOfTransport) (leftInvariance : FrameLeftInvarianceOfBaseInvariance)
    (teichmullerDiagonalBase : TeichmullerDiagonalBaseOfTransport) (teichmullerShearBase : TeichmullerShearBaseOfTransport) (one : PrincipalDiagonalBaseOfTeichmullerShears) (unit : UnitRowScalingOfDiagonalBase)
    (auxData : ShearBaseOfUnitRowScaling) (shearMatrix : FrameRowShearOfShearBase) : CombinationLawsOfFrameTransport :=
  frame_combination_laws_of_transport frameLinearity gram sub normal leftInvariance teichmullerDiagonalBase
    (principal_diagonal_base_of_transport frameLinearity gram sub leftInvariance teichmullerDiagonalBase teichmullerShearBase one) unit auxData shearMatrix

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
