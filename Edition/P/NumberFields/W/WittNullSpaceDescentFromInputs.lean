/- Reading edition
Assembles Witt null space descent from homogenization and substitution laws, coefficient
and weight laws, transfer reductions, level bounds, scaling and evaluation laws.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open ArithmeticCore.E.PositivelyHomogeneous (HomogenizationLaws SubstitutionLaws2 InversePowCoeffBounds WittMulSupportWeights)

theorem witt_null_space_descent_of_inputs (hH : HomogenizationLaws) (hΦ : SubstitutionLaws2) (hB : InversePowCoeffBounds) (hW : WittMulSupportWeights) (hAction : RelationCoefficientSubstitutionLaws) (hBalance : HomogenizedRelationExactWeights)
    (hRT : RelationProductTransferReduction) (hPLe : SelectedFrobeniusPowerTransfer) (hDegreeInput9 : BoundedSlotBezoutIdentity) (hN : LevelExponentAndDegreeBounds) (hC : NullSpaceTransferReduction) (hSc : ExactWeightScalingLaw)
    (hAux10 : HomogenizedEvaluationAtOne) (hCoeffVanish2 : ScaledSubstitutionEvaluation) (hE : HomogenizationSubstitutionImplication) (hKSub : WittNullSpaceDescentReduction) : WittVanishingDescent :=
  hKSub (hC hH hΦ (hRT hH hΦ hB hW hAction hBalance) hPLe hDegreeInput9 hN) (hE hH hΦ hSc hAux10 hCoeffVanish2)

end ArithmeticCore.NumberFields.PositivelyHomogeneous
