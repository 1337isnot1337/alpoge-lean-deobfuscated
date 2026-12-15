/- Reading edition
Combines the proven reduction steps on chart localization, base change, local patches,
forms and scaling to obtain the main theorem, plus existence of a trivial family with a
local patch.
-/

module
public import P.AbelianHeights.L.LocalPatchExistenceAndAssembly
public import P.AbelianHeights.D.DatumFromChartsAssembly
public import P.AbelianHeights.M.MainFlatnessAssembly
public import P.AbelianHeights.T.TrivialRationalFunctionInstance
public import P.AbelianHeights.C.CechExactnessUnderBaseChange
public import P.AbelianHeights.I.InjectiveAlgebraMapDescent
public import P.AbelianHeights.T.TorusAsChartLocalization
public import P.AbelianHeights.C.ChartPointExtension
public import P.AbelianHeights.C.ChartKernelDescription
public import P.AbelianHeights.H.HomogeneousDehomogenizationSaturation
public import P.AbelianHeights.H.HomogeneousIdealBaseChange
public import P.AbelianHeights.C.CoordinatesFromChartKernels
public import P.AbelianHeights.G.GradedPieceBaseChangeInjectivity
public import P.AbelianHeights.G.GradedPieceRangeAfterBaseChange
public import P.AbelianHeights.P.PrincipalOpenLocalization
public import P.AbelianHeights.C.ChartBaseChangeAlongLocalization
public import P.AbelianHeights.L.LocalHypothesisImpliesTarget
public import P.AbelianHeights.F.FrameLocalizationTransfer
public import P.AbelianHeights.R.RelationIdealLocalization
public import P.AbelianHeights.G.GradedPieceLocalization
public import P.AbelianHeights.G.GradedRankUnderLocalization
public import P.AbelianHeights.J.JacobianCoordinatesLocalize
public import P.AbelianHeights.M.MinorAdjugateIdentities
public import P.AbelianHeights.T.TorusChartProperties
public import P.AbelianHeights.C.ChartDerivationExtendsToTorus
public import P.AbelianHeights.K.KaehlerBasisFromInvertibleMinor
public import P.AbelianHeights.S.ScaleEigenspaceGradingLift
public import P.AbelianHeights.G.GradedAlgebraScalingAutomorphism
public import P.AbelianHeights.L.LocalPatchFromLocalization
public import P.AbelianHeights.N.NonzeroDivisorOnReduction
public import P.AbelianHeights.D.DenominatorPowerInMinorIdeal
public import P.AbelianHeights.I.IntegralityFromMinorDenominators
public import P.AbelianHeights.S.ScaleHypothesesDatumAssembly
public import P.AbelianHeights.C.CompatibleFormsConstruction
public import P.AbelianHeights.S.SplittingOfCompatibleForms
public import P.AbelianHeights.C.CoordinateRescalingImplication
public import P.AbelianHeights.R.RankBoundForFormEvaluations
public import P.AbelianHeights.W.WeierstrassIndependence
public import P.AbelianHeights.P.PatchMorphismAcrossBaseRings
public import P.AbelianHeights.F.FormCompatibilityUnderMorphisms
public import P.AbelianHeights.D.DeterminantOneReduction
public import P.AbelianHeights.S.ScalingPropertiesOfChartSystems
public import P.AbelianHeights.S.ScaleEigenvectorSpanning
public import P.AbelianHeights.S.ScalingMorphismConstruction
public import P.AbelianHeights.S.ScalingWeightsReduction

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open SlotRelation

theorem chartLocalizationProperties_holds : chartLocalizationProperties := local_hypothesis_implies_target chartLocalizationEquiv_holds

theorem patchDatumOnPrincipalOpen_holds : patchDatumOnPrincipalOpen :=
  localPatches_of_localization principalOpenLocalizes_holds chartLocalizationProperties_holds frameLocalizes_holds
    relationIdealLocalizes_holds gradedFormsLocalize_holds gradedRankLocalizes_holds jacobianCoordsLocalize_holds
    cechExactnessBaseChanges_holds

theorem goodBaseChangeCriterion_holds : goodBaseChangeCriterion :=
  goodBaseChange_of_steps descends_along_injective_algHom injectiveOfNonzeroDivisor_holds chartPointExtends_holds
    (coordinatesFromKernelSteps_holds chartKernelDescription_holds exists_pow_X_mul_mem_of_mem_sup map_homogeneous_ideal_closed)
    gradedPieceInjectivity_holds gradedPieceRangeDescription_holds global_sections_homogeneous homogeneous_kernel_mem_ideal

theorem formsMatchDerivatives_holds : formsMatchDerivatives :=
  rescaled_coordinate_implication minorIdentities_holds

theorem localPatchesExist_holds : localPatchesExist :=
  localPatchesExist_of_inputs principalOpenLocalizes_holds patchDatumOnPrincipalOpen_holds
    (nonzeroDivisorReduction_holds principalOpenLocalizes_holds chartLocalizationProperties_holds) goodBaseChangeCriterion_holds
    (scaleDatumReduction_holds torusChartProperties_holds chartDetectionExtendsToTorus_holds kaehlerBasisFromMinor_holds
      exists_datum_from_charts_proof)
    compatibleFormsExist_holds (orthonormalColumnsReduction_holds formsMatchDerivatives_holds)

theorem main_flatness_holds : ArithmeticCore.AbelianHeights2.atlasExistenceStatement :=
  main_of_inputs principalOpenLocalizes_holds localPatchesExist_holds
    (patchMorphismReduction_holds minorIdentities_holds tensorLiftProperty_holds torusChartProperties_holds)
    (formsCompatibleReduction_holds minorIdentities_holds)
    (detOneReduction_holds minorIdentities_holds) gradedScalingAutomorphism_holds
    (scalingMorphismReduction_holds systemScalingProperties_holds tensorLiftProperty_holds)
    (scalingWeightsReduction_holds systemScalingProperties_holds) (denominatorPowerReduction_holds principalOpenLocalizes_holds)
    (integralityFromMinorIdeal_holds (denominatorPowerReduction_holds principalOpenLocalizes_holds))
    (formsSplitReduction_holds minorIdentities_holds)
    (weierstrassIndependenceReduction_holds formsMatchDerivatives_holds chartPointExtends_holds)
    (gradingExists_of_spanning scaleEigenvectorsSpan_holds localPointData_holds torusChartProperties_holds) systemScalingProperties_holds

theorem of_cech_quotient : trivialFamilyExists := trivial_instance_exists AlgebraicTools.main_flatness_theorem

theorem exists_local_patch_trivial_family (k : Type) [Field k] :
    ∃ (F : ScaledDerivationSetup ℤ (RatFunc ℚ) 0) (ρ : F.GradedReduction2 k),
      Nonempty (LocalPatch ρ 1 (FractionRing ρ.Red)) := by
  obtain ⟨F, i, E, h, hρ⟩ := of_cech_quotient
  obtain ⟨ρ⟩ := hρ k
  exact ⟨F, ρ, localPatchesExist_holds _ _ _ F k ρ i E 1 _ (AlgHom.id _ _) Function.injective_id
    (h ▸ dvd_rfl) (by simp)⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
