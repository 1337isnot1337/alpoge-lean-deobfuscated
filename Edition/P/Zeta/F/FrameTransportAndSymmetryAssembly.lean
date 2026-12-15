/- Reading edition
Combines label-symmetry monoid, congruence, transvection, and Teichmüller diagonal laws to
assemble frame transport, and combines linearity, Gram, restriction, diagonal, and shear
laws into frame combination laws.
-/

module

public import P.Zeta.L.LabelSymmetryStatementDefinitions
public import P.Zeta.T.TransportConsequenceStatements

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open ZetaTheory.WittFrameConstruction

theorem coordinate_transport_step (mul : LabelSymmetryOneAndMul) (congr : LabelSymmetryModPowCongruence) (totalVariationDistance : IntTransvectionLabelSymmetry) (sc : TeichmullerDiagonalLabelSymmetry)
    (fin : FrameTransportOfDetOneLabelSymmetry) : FrameTransportOfMatrixLaws := by
  intro ctx frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (ctx p n B (fun g => HasLabelSymmetry ξ g) (fun a b c hab => totalVariationDistance p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem frame_combination_laws_of_transport (baseData18 : FrameLinearityOfTransport) (gram : FrameGramFormulaOfTransport) (sub : SubframeRestrictionOfTransport) (normal : GaussianLimitsOfTransport) (comparisonData4 : FrameLeftInvarianceOfBaseInvariance)
    (limitData2 : TeichmullerDiagonalBaseOfTransport) (one : PrincipalDiagonalBaseOfTransport) (unit : UnitRowScalingOfDiagonalBase) (auxData7 : ShearBaseOfUnitRowScaling) (shearMatrix : FrameRowShearOfShearBase) :
    CombinationLawsOfFrameTransport := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : UnitRowScalingInvariance ξ := unit lim comparisonData4 limitData2 one p W n ζ ξ κ hn hp ex rule tr
  have as : FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ := baseData18 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.hEquivariant, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shearMatrix lim comparisonData4 auxData7 p W n ζ ξ κ hn hp ex rule tr u⟩

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
