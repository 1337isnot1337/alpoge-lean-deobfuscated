/- Reading edition
Assembles principal open localization, local patch existence, patch morphism, tensor lift,
torus chart, form compatibility, determinant and scaling reductions to prove atlas data
exists.
-/

module
public import P.AbelianHeights.A.AtlasDataAssembly
public import P.AbelianHeights.L.LogChartFactorizationData
public import P.AbelianHeights.P.PatchMinorDeterminantIdentity
public import P.AbelianHeights.D.DerivationViaJacobianCoordinates
public import P.AbelianHeights.P.PatchTransitionCompatibility
public import P.AbelianHeights.S.ScalingActionOnPatchCoordinates
public import P.AbelianHeights.M.MainFlatnessTheoremAssembly

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open SlotRelation LogChartPatching atlasDataExists

public theorem atlasDataExists_holds : atlasDataExists :=
  atlas_data_exists_of_components principalOpenLocalizes_holds localPatchesExist_holds
    (patchMorphismReduction_holds minorIdentities_holds tensorLiftProperty_holds torusChartProperties_holds)
    (formsCompatibleReduction_holds minorIdentities_holds)
    (detOneReduction_holds minorIdentities_holds) gradedScalingAutomorphism_holds
    (scalingMorphismReduction_holds systemScalingProperties_holds tensorLiftProperty_holds)
    (scalingWeightsReduction_holds systemScalingProperties_holds) (denominatorPowerReduction_holds principalOpenLocalizes_holds)
    (integralityFromMinorIdeal_holds (denominatorPowerReduction_holds principalOpenLocalizes_holds))
    (formsSplitReduction_holds minorIdentities_holds)
    (weierstrassIndependenceReduction_holds formsMatchDerivatives_holds chartPointExtends_holds)
    (gradingExists_of_spanning scaleEigenvectorsSpan_holds localPointData_holds torusChartProperties_holds) systemScalingProperties_holds
    (model_derivation_of_det_and_deriv patch_minor_det_eq_image derivation_jacobian_formula_holds) minorRatio_transport_holds scalingActsOnPatchCoords_holds

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
