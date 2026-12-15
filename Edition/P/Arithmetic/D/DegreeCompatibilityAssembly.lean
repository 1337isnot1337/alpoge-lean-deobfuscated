/- Reading edition
Combines coordinate and limit hypotheses with transfer and approximation implications to
assemble the intermediate laws and derive the two final parameter conclusions.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

namespace ArithmeticCore.E.DegreeCompatible

theorem assemble_degree_transfer_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws)
    (base_of_vw : GeodesicGradingReduction)
    (aux_of_vw : GradedTransvectionReduction)
    (prelim_of_vw : GradedMatrixTransferReduction)
    (hTransfer28 : HeightTransferReduction)
    (transfer_input_of_vw : CombinationBoundsReduction)
    (hRelBase : CombinationGramIdentitiesReduction)
    (transfer_aux_of_vw : GramDistanceBlockBoundReduction)
    (hRelLift : CombinationActionReduction)
    (combine_transfer_inputs : SingleWeightTransferReduction)
    (hTransfer4 : LogWeightedPrimeTransferReduction)
    (side_condition_of_vw : ApproximationMonoReduction)
    (aux_input_of_vw : ApproximationCenteringReduction)
    (hRelStep : UniformRenamingApproxReduction)
    (derived_of_intermediate : ActionTransferReduction)
    (consequence_of_vw : AdaptedApproximationReduction)
    (supporting_fact_of_vw : ApproximationChangeTargetReduction)
    (aux_condition_of_vw : ApproximationChangeFamilyReduction)
    (precondition_of_vw : CoordinateTransferReduction)
    (consequence_of_transfer : PairedHeightTransferReduction)
    (aux_of_transfer : ApproxDistanceWitnessReduction)
    (consequence_of_aux_input : WittCenteringReduction)
    (component_of_vw : WittZeroExtensionReduction)
    (supplement_of_vw : WittTransvectionReduction)
    (secondary_aux_of_vw : WittDiagonalScalingReduction)
    (derive_transfer_consequence : WittAdditionReduction)
    (final_aux_of_vw : WittSmulReduction)
    (joint_of_transfer : WittDistanceAndGramReduction)
    (companion_of_input : WittNormAndMomentReduction)
    (side_fact_of_vw : WittAlternateCombinationReduction)
    (joint_aux_of_vw : FunctionTransferReduction)
    (combine_joint_and_companion : CenteredGramEstimateReduction)
    (hSmul : DegreeRenamingReduction)
    (degree_nat_scaling_of_laws : DegreeNatScalingReduction) :
    DegreeTransferLaws := by
  have hVWCondition2 : GradedFamilyOfGeodesicProfile := base_of_vw hV hW
  have hVWProperty : GradedFamilyTransvection := aux_of_vw hV hW
  have hTransferSetup : GradedFamilyMatrixTransfer := prelim_of_vw hV hW
  have transfer : HeightTransfer2 := hTransfer28 hV hW
  have hTransferInput : PrimePowerCombinationBounds := transfer_input_of_vw hV hW
  have hCombinationGramIdentities : CombinationGramIdentities := hRelBase hV hW
  have hCombinationProperty : GramDistanceBlockBound := transfer_aux_of_vw hV hW
  have hCombinationActionLaws : CombinationActionLaws := hRelLift hV hW
  have hActionTransfer : RenamingCombinationConsequences := combine_transfer_inputs hV hW hTransferInput hCombinationActionLaws
  have hCombinedTransfer : LogWeightedPrimeTransfer := hTransfer4 hV hW transfer hTransferInput hCombinationActionLaws hActionTransfer
  have hApproximationSetup : ApproximationMono := side_condition_of_vw hV hW
  have hApproxMapBoth : ApproximationCentering := aux_input_of_vw hV hW
  have hApproximationInput : UniformRenamingApproximation := hRelStep hV hW
  have hDerivedApproximation : ActionTransfer := derived_of_intermediate hV hW hApproximationInput
  have hVWEstimate : ApproximationAdaptedTransfer := consequence_of_vw hV hW
  have hVWBound : ApproximationChangeTarget := supporting_fact_of_vw hV hW
  have hVWRelation2 : ApproximationChangeFamily := aux_condition_of_vw hV hW
  have hPairedSetup : CoordinateTransferPrecondition := precondition_of_vw hV hW
  have hPairedHeightEstimate : PairedHeightTransfer := consequence_of_transfer hV hW transfer
  have hPairedPrimeEstimate : ApproximationDistanceWitness := aux_of_transfer hV hW transfer
  have hApproxMapConsequence : WittRepresentationCentering := consequence_of_aux_input hV hW hApproxMapBoth
  have hVWCondition3 : WittRepresentationZeroExtension := component_of_vw hV hW
  have hVWProperty2 : WittRepresentationTransvection := supplement_of_vw hV hW
  have hPairedInput : WittRepresentationDiagonalScaling := secondary_aux_of_vw hV hW
  have hPairedConsequence : WittRepresentationAddition := derive_transfer_consequence hV hW hPairedHeightEstimate
  have hJointSetup : WittRepresentationSmul := final_aux_of_vw hV hW
  have hJointTransfer : WittDistanceAndGramBounds := joint_of_transfer hV hW transfer hCombinationGramIdentities hPairedPrimeEstimate
  have hGramConsequence : WittNormAndFirstMomentBounds := companion_of_input hV hW hCombinationGramIdentities
  have hVWRelation : WittAlternateCombinationApprox := side_fact_of_vw hV hW
  have hVWCondition : FunctionTransfer := joint_aux_of_vw hV hW
  have hJointConsequence : JointEstimateCombination := combine_joint_and_companion hV hW hJointTransfer hGramConsequence
  have hVWProperty3 : DegreeRenamingInvariance := hSmul hV hW
  have nat_smul_degree_le : DegreeNatScalingBound := degree_nat_scaling_of_laws hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem assemble_degree_conclusions (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hGeodesicReduction : GeodesicGradingEstimateReduction)
    (hAdditionalInput : WittMassEstimateReduction) :
    DegreeTransferConsequences :=
  ⟨hGeodesicReduction hV hW hR, hAdditionalInput hV hW hR⟩

end ArithmeticCore.E.DegreeCompatible
