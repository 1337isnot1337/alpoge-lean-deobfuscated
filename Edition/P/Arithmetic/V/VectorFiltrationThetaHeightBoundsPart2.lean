/- Reading edition
Assembles vector filtration estimates and bounds the auxiliary level by Ackermann growth
to derive theta height bounds for levels divisible by an explicit factorial.
-/

import P.Arithmetic.A.AckermannBoundsForReductionHeightsPart2
import P.AbelianHeights.D.DiagonalThetaConstantFactorization
import P.AbelianHeights.R.RegularSystemForwardStep
import P.AbelianHeights.S.SeparationHeightReductionAssembly
import P.AbelianHeights.A.AtlasRelationCompatibility
import P.AbelianHeights.W.WittRelationExistence
import P.AbelianHeights.W.WittMorphismTransferProof
import P.AbelianHeights.F.FlatReductionLocalization
import P.AbelianHeights.B.BoxCoordinateDeterminants
import P.AbelianHeights.G.GradedScalingOfWittRelations
import P.AbelianHeights.R.RootsColumnExchangeConstruction
import P.AbelianHeights.D.DualNumberThetaSpecialization
import P.AbelianHeights.B.BilinearFormMinorPolynomials
import P.AbelianHeights.F.FormToPointReductionProof
import P.AbelianHeights.A.AtlasDataAssemblyPart2
import P.AbelianHeights.M.ModelFrameConstruction
import P.AbelianHeights.T.ThetaQuadraticNormalFormBounds
import P.AbelianHeights.L.LowerHeightTransferProofPart2
import P.AbelianHeights.U.UpperHeightBoundForThetaFormsPart2
import P.AbelianHeights.F.FormsTransportAssembly
import P.AbelianHeights.L.LiftRelativeHeightAssembly
import P.AbelianHeights.J.JacobianGenericTranscendence
import P.AbelianHeights.T.ThetaArithmeticAssembly
import P.AbelianHeights.G.GradientDeterminantLowerBound
import P.AbelianHeights.T.ThetaTransformationExistence
import P.AbelianHeights.H.HarmonicPairingSeriesExpansion
import P.AbelianHeights.H.HarmonicSeparationOfPolynomials
import P.AbelianHeights.C.CechWittCarryProof
import P.AbelianHeights.C.ColumnExchangeLiftProof
import P.AbelianHeights.B.BoxEstimatesAssembly
import P.AbelianHeights.C.ConeDataSizedLiftProof
import P.AbelianHeights.C.ChainRuleExtensionProof
import P.AbelianHeights.S.SymmetricPencilNondegeneracy
import P.AbelianHeights.P.PDerivationChainRule
import P.AbelianHeights.B.BoxGapReductionAssembly
import P.AbelianHeights.S.SectionsReductionAssembly
import P.AbelianHeights.R.RemainderReductionAssembly
import P.AbelianHeights.J.JacobianMinorPrimeAvoidance
import P.AbelianHeights.A.ArchimedeanExpansionBound
import P.AbelianHeights.D.DiscriminantDenominatorViaValuations
import P.AbelianHeights.R.RecurrenceThresholdAssemblyPart2
import P.AbelianHeights.P.PrimalityLiftAssemblyPart2
import P.AbelianHeights.T.ThetaGradientQuarticRelations
import P.AbelianHeights.T.TangentHeightStepAssembly
import P.AbelianHeights.D.DiscriminantHeightAssembly
import P.AbelianHeights.T.ThetaModularityReduction
import P.AbelianHeights.I.IteratedGrowthUniformityBounds
import P.AbelianHeights.C.ConeMetricVolumeBound

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem ArithmeticCore.V.Vojta ArithmeticCore.Effective.TranscendenceBasisAlgSize ArithmeticCore.Effective.EffectiveHeightBounds3 PeriodLatticeRealization
open scoped Nat

theorem vector_filtration_parameter_estimates : VectorFiltrationSystem.AuxiliaryParameterEstimates where
  additionLawsExistIff := growth_closure_properties_hold
  diagonal := diagonal_theta_factorization
  invertible := symmetricPencilNondegenerate_holds
  volume := liftMetricVolumeBound_holds
  form := form_polynomial_lift
  pointData4 := formToPointReduction_holds
  point := cone_metric_height_reduction
  chain := p_derivation_chain_rule
  minor := primeAvoidsJacobianMinor_holds
  jets := chainRuleImpliesExtension_holds
  generators8 := discriminant_denominator_bound
  forms2 := forms_transport
  projection := primalityImpliesLift_holds
  levelZero := remainderReductionStep_holds2
  sections := sections_reduction
  kernel := boxKernelLowerBound
  auxiliaryValue2 := liftRelativeHeightBound_holds
  generic2 := genericSequence_holds
  step := main_result_of_auxiliary_bounds
  all := forwardStep_implies_importedBelow
  evaluation := wittMorphismTransfer_holds
  cechWittCarry_holds := cechWittCarry_holds
  sectionFamily_exists := transferImpliesExistence_holds
  shape := transferImpliesGrading_holds
  change := atlasRelationsCompatible_holds
  flat := flat_reduction
  rank := atlasLinearIndependence_holds
  rootData := atlasDataExists_holds
  roots := roots_column_exchange
  positivity := recurrenceThresholdReduction_holds
  sizeCheck := gradient_relations_exist
  sized := coneDataSizedLift_holds
  boxEstimatesHold_proof := boxEstimatesHold_proof
  stageBound2 := model_frame_lift
  auxiliary := columnExchangeLift_holds
  complex := specialization_exists
  points := theta_statement_holds
  top := discriminantHeightBound_holds

def auxiliaryFiltrationLevel : ℕ → ℕ → ℕ := combinedLevel3 separationLevel nonvanishingLevel

theorem auxiliaryFiltrationLevel_bound : SeparationWithHeights auxiliaryFiltrationLevel :=
  separation_heights_assembly thetaNormalFormBound_holds upper_height_transfer lowerHeightTransfer_holds (modularityReduction_holds thetaTransformationExists_holds harmonic_pairing_expansion)
    (uniformity_reduction harmonic_pairing_expansion) _ _ (harmonic_separation thetaTransformationExists_holds) gradient_det_lower_bound

theorem auxiliary_filtration_level_le_ack (g n : ℕ) : auxiliaryFiltrationLevel g n ≤ ack 6 (g + n + 5) := by
  have h := isGrowthFunction_ack_iterate (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (iterate_le_ack_succ_fivefold (c := 100) le_rfl ?_ (by omega)).trans (iterate_ack_le_ack_succ 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := separationLevel_le_iterate h g n
  have h₂ := (nonvanishingLevel_le_iterate h g).trans (h.iterate_growth_le_tower le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold auxiliaryFiltrationLevel combinedLevel3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_aux_le_iterate_8 h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem theta_height_bound_auxiliary_level : thetaHeightDiscriminantBound2 (reductionDepthIndex auxiliaryFiltrationLevel) fun g n M d => ack 23 (g + n + M + d + 5) :=
  height_bound_ack_twenty_three vector_filtration_parameter_estimates auxiliaryFiltrationLevel_bound

theorem theta_height_bound_factorial_level : thetaHeightDiscriminantBound2 (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (theta_height_bound_auxiliary_level g n).2 M hM
    ((Nat.dvd_factorial (theta_height_bound_auxiliary_level g n).1 (reduction_depth_le_ack_nine auxiliary_filtration_level_le_ack g n)).trans hd)⟩

end ArithmeticCore.Effective.TwoPoleHeights
