/- Reading edition
Combines frame transport, Teichmüller shear invariance, and principal-unit reduction to
prove principal-unit diagonal transport, then incorporates normalization, unit-row, and
shear laws to deduce frame combination laws.
-/

module

public import P.Zeta.F.FrameTransportAndSymmetryAssembly
public import P.Zeta.T.TeichmullerShearAndPrincipalUnitLaws

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open ZetaTheory.WittFrameConstruction

theorem principal_diagonal_base_of_transport (baseData18 : FrameLinearityOfTransport) (gram : FrameGramFormulaOfTransport) (sub : SubframeRestrictionOfTransport) (comparisonData4 : FrameLeftInvarianceOfBaseInvariance)
    (limitData2 : TeichmullerDiagonalBaseOfTransport) (frobeniusInput : TeichmullerShearBaseOfTransport) (one : PrincipalDiagonalBaseOfTeichmullerShears) : PrincipalDiagonalBaseOfTransport :=
  fun lim => one lim baseData18 sub gram comparisonData4 limitData2 frobeniusInput

theorem frame_combination_laws_of_shear_base_data (baseData18 : FrameLinearityOfTransport) (gram : FrameGramFormulaOfTransport) (sub : SubframeRestrictionOfTransport) (normal : GaussianLimitsOfTransport) (comparisonData4 : FrameLeftInvarianceOfBaseInvariance)
    (limitData2 : TeichmullerDiagonalBaseOfTransport) (frobeniusInput : TeichmullerShearBaseOfTransport) (one : PrincipalDiagonalBaseOfTeichmullerShears) (unit : UnitRowScalingOfDiagonalBase)
    (auxData7 : ShearBaseOfUnitRowScaling) (shearMatrix : FrameRowShearOfShearBase) : CombinationLawsOfFrameTransport :=
  frame_combination_laws_of_transport baseData18 gram sub normal comparisonData4 limitData2
    (principal_diagonal_base_of_transport baseData18 gram sub comparisonData4 limitData2 frobeniusInput one) unit auxData7 shearMatrix

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
