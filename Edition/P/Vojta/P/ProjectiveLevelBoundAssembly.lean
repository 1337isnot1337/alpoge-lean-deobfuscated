/- Reading edition
Defines iterated base-growth levels and several reduction propositions, and shows that
consecutive levels form forward steps. Packages many estimate inputs into one structure
and assembles them into the final pair of conclusions.
-/

import P.Vojta.L.LaurentFrameAuxiliaryAndHeightHypotheses
import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses
import P.PrimeSelection.P.PrimeSelectionGrowthReductions
import P.Arithmetic.E.ExplicitNumberFieldReductionFactors

namespace ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate

def PrimeSelectionFromUniformBounds : Prop := AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth) → numberFieldVanishingReduction importedBlockSize →
  holdsAfterForwardStep UniformNumberFieldPrimeSelectionBound
def FrobeniusRepresentationFromElimination : Prop := Lifts3.HomogeneousClearing → PolynomialElimination.Elimination → ∀ a G G', ForwardStep a G G' → BoundedFrobeniusDerivativeRepresentation a G'

def importedProjectiveLevelBound (a i : ℕ) : ℕ → ℕ := (baseGrowth a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_eq_top_of_le_neg (additionLawsExistIff : GrowthIterationProperties) {G : ℕ → ℕ} (h : ∀ b, importedProjectiveLevelBound a (i + 1) b ≤ G b) : ForwardStep a (importedProjectiveLevelBound a i) G :=
  ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).2.2.2 i G h

theorem forward_step_projective_level_of_lt (additionLawsExistIff : GrowthIterationProperties) (h : i < j := by norm_num) : ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) :=
  step_eq_top_of_le_neg additionLawsExistIff fun b => ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure LaurentFrameAuxiliaryInputs : Prop where
  additionLawsExistIff : GrowthIterationProperties
  card_weightLevel_sqrt_growth : IteratedBaseGrowthAddBound
  context2 : ArithmeticBoundInputs
  hAuxTower : PrimeSelectionFromUniformBounds
  wide : UniformAuxiliaryVanishingReduction
  homogeneousRelationReduction : WeightedHomogeneousRelationReduction
  hChainStep2 : DenominatorProductBound
  hHeightOne3 : DegreeOnePeriodReduction
  root : WeightedRootBoundOfForwardStep
  trace : WeightedSumFromRootBound
  hLevelBound18 : LevelDescentFromWeightedSum
  cover : PeriodDegreeReduction
  clearing : FrobeniusRepresentationFromElimination
  embedCoordVars2 : SimpleRootToPowerBasisExpansion
  vanishing : genericVanishingTransfer
  components : FiniteGenericWittComponents
  one : GenericSectionFromComponents
  norm : PowerBasisExpansionToBaseMultiple
  taylor : WittProductDerivativeStep
  family : SectionExpansionStep
  formulaSize : holdsAfterForwardStep MonomialChartPeriodRepresentation
  formula : LaurentFrameAuxiliaryReduction

theorem laurent_frame_auxiliary_bound_of_inputs (s : LaurentFrameAuxiliaryInputs)
    (hAuxTower : AbcCriteria.UniformBound PrimeSelectionBound (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth)) (pass : numberFieldVanishingReduction importedBlockSize)
    (clear : Lifts3.HomogeneousClearing) (elim : PolynomialElimination.Elimination) (lifts : PeriodTransferOfLevelDownwardClosure) (sizes : Finite2.selectedPlaceHeightBound) (a : ℕ) :
    HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) := fun _ _ h => forward_step_projective_level_of_lt s.additionLawsExistIff h
  have leaf : ∀ {P}, holdsAfterForwardStep P → ∀ j, P (importedProjectiveLevelBound a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have hLevelAddBound : ∀ b Q, importedProjectiveLevelBound a 2 (b + Q) ≤ (Q + 2) ^ importedProjectiveLevelBound a 2 b := fun b Q => by
    have := s.card_weightLevel_sqrt_growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.hAuxTower hAuxTower pass) 0)
  have st := s.homogeneousRelationReduction a _ _ (up 2 3 (by norm_num)) hLevelAddBound wi (leaf s.context2.algebra 1) (leaf s.context2.short 1)
    (leaf s.context2.specializationHeight 1)
  have hTreeLeft := s.hChainStep2 a _ _ (up 3 4 (by norm_num)) (leaf s.context2.wittMembership 2) (leaf s.context2.specializationHeight 2) st
  have hTreeMerge := s.hHeightOne3 a _ _ (up 4 5 (by norm_num)) hTreeLeft (leaf s.context2.merge 3) (leaf s.context2.jacobianMatrix 3)
    (leaf s.context2.input 3) (leaf s.context2.specializationHeight 3) (leaf s.context2.height 3)
  have hRoot := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.hLevelBound18 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) hRoot)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.context2.weights 4) (leaf s.context2.base 4) de hTreeMerge
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.embedCoordVars2 a _ _ (up 1 3 (by norm_num)) hRoot)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.embedCoordVars2 a _ _ (up 1 2 (by norm_num)) hRoot))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.context2.hInputFamily 0))
    (s.clearing clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (step_eq_top_of_le_neg s.additionLawsExistIff h) fa (leaf s.formulaSize 5) pr

theorem main_conclusions_of_inputs (initial : LeadingComponentPullback) (linear : WeightedLinearPartCalculus) (triangular : Basic2)
    (hInputFamily : WittApproximationFromChainRule) (hGenericLifting : GenericApproximationFromWittApproximation) (hInitialLift : TranslationInvarianceFromPullback) (order : NormalDegreeFromWittApproximation)
    (chart2 : ScaledComponentFromPullback) (tensor : AdaptedRescalingFromLeadingFormBounds) : GenericWittApproximation ∧ AdaptedRescalingRepresentation :=
  ⟨hGenericLifting (hInputFamily linear),
    tensor (hInitialLift linear initial) (order linear initial (hInputFamily linear)) triangular (chart2 linear initial)⟩

end ArithmeticCore.V.FourPointHypotheses
