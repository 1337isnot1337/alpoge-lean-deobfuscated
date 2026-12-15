import RationalAbc.Elimination.BaseFieldElimination
import RationalAbc.Elimination.BoxRemainder
import RationalAbc.Elimination.ClosedFieldElimination
import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.ClosedSupportPower
import RationalAbc.Elimination.ComplementTranslation
import RationalAbc.Elimination.CoordinateRemoval
import RationalAbc.Elimination.DeterminantPower
import RationalAbc.Elimination.EliminateVariable
import RationalAbc.Elimination.GridExtensionCore
import RationalAbc.Elimination.HomogeneousLiftLevelZero
import RationalAbc.Elimination.IdealPowerDerivative
import RationalAbc.Elimination.IdealPowerDescent
import RationalAbc.Elimination.IdealPowerReduction
import RationalAbc.Elimination.IrreducibleFactor
import RationalAbc.Elimination.LeadingCoefficient
import RationalAbc.Elimination.LevelZeroInduction
import RationalAbc.Elimination.LevelZeroStrict
import RationalAbc.Elimination.MultislotCriterion
import RationalAbc.Elimination.OneSlotCriterion
import RationalAbc.Elimination.OneSlotGrid
import RationalAbc.Elimination.PolynomialDependence
import RationalAbc.Elimination.ProductWeights
import RationalAbc.Elimination.SlotSlice
import RationalAbc.Elimination.SubspaceReduction
import RationalAbc.Elimination.Support
import RationalAbc.Elimination.WeightedRemainder

/-!
# Grid extension and homogeneous elimination

Project 11, P.M00775 and P.M85002. Original mathematics by Alpöge–Anonymous–Claude.
Two conclusions use the same reduction to level zero. The grid branch
first works in one slot and then in all dimensions. The certificate
branch extracts a homogeneous form over the algebraic closure and
descends it to the original field. The two projections at the end
require no further hypotheses.
-/

namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 96–106
theorem assemble_grid_and_elimination
    (dependence : PolynomialDependence) (subspace : SubspaceReduction)
    (remainder : UniqueBoxRemainder) (weight : WeightedRemainderBound)
    (divisor : DivisorPreservesSupport) (pair : EliminateVariableFromPair)
    (relation : LeadingCoefficientReduction) (determinant : DeterminantReduction)
    (generators : IdealPowerReduction) (descent : IdealPowerDescentFromReduction)
    (stable : DerivativePreservesClosedSupport) (shift : TranslationOnComplement)
    (power : SupportPowerReduction) (derivatives : IdealPowerDerivativeBound)
    (extremes : ProductWeightExtremes) (factor : IrreducibleFactorFromExtremes)
    (nonzero : NonzeroLevelZeroDerivative) (removeCoord : CoordinateRemovalReduction)
    (iterateRemoval : LevelZeroInduction) (lift : HomogeneousLiftFromLevelZero)
    (vanish : OneSlotGridVanishing) (slice : SliceCommutesWithTranslation)
    (oneSlot : OneSlotCriterionReduction) (manySlots : MultislotCriterionReduction)
    (extendGrid : GridExtensionReduction) (closedField : ClosedFieldReduction)
    (baseField : BaseFieldReduction) :
    Preliminary.GridExtension gridBound ∧ Certificates.Elimination :=
  have bound := power (determinant remainder weight divisor (relation dependence subspace)) shift
  have reduce := iterateRemoval bound
    (removeCoord stable divisor pair extremes bound derivatives (factor extremes) nonzero)
  have eliminate := baseField (closedField reduce (descent (generators dependence subspace)) lift)
  ⟨extendGrid (manySlots slice (oneSlot reduce derivatives vanish)), eliminate⟩

-- Project 11 · P.M85002 · lines 32–36
theorem grid_and_elimination : Preliminary.GridExtension gridBound ∧ Certificates.Elimination :=
  assemble_grid_and_elimination
    polynomial_dependence reduce_subspace_preserving_image unique_box_remainder
    weighted_remainder_bound divisor_preserves_support eliminate_variable_from_pair
    construct_leading_coefficient_relation determinant_ideal_power reduce_ideal_powers
    descend_from_ideal_power derivative_preserves_closed_support translation_on_complement
    power_bound_for_closed_support ideal_power_derivative_bound product_weight_extremes
    extract_irreducible_factor nonzero_level_zero_derivative remove_higher_coordinate
    reduce_to_level_zero homogeneous_lift_from_level_zero one_slot_grid_vanishing
    slice_commutes_with_translation one_slot_zero_criterion_of_reduction
    multislot_zero_criterion_of_one_slot grid_extension elimination_over_algebraically_closed
    descend_elimination_to_base_field

-- Project 11 · P.M85002 · line 38
theorem factorial_grid_extension : Preliminary.GridExtension gridBound := grid_and_elimination.1

-- Project 11 · P.M85002 · line 40
theorem elimination : Certificates.Elimination := grid_and_elimination.2

end RationalAbcReading.Elimination
