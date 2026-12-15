/- Reading edition
Combines extensionality, conjugation and underlying point results with auxiliary
constructions to establish two structural inputs for Galois image estimates.
-/

module
public import P.AdditionalResults.Q.QuadraticRootDiscriminantAssembly
public import P.AdditionalResults.E.ExplicitLargeImageContradiction
public import P.AdditionalResults.P.PrimeLogSumAndCompatibility
public import P.AdditionalResults.G.GlobalWeightedCongruenceEstimate
public import P.AdditionalResults.A.AuxiliaryFunctionGlobalSizeBound
public import P.AdditionalResults.W.WeightedMatrixFormConstruction
public import P.AdditionalResults.L.LocalModularLeadingCoefficient
public import P.AdditionalResults.T.TorsionCoordinateReductionAndOrbits
public import P.AdditionalResults.F.FrameConjugationAndMatrixTransport
public import P.AdditionalResults.G.GaloisImagesAndModularInterpretations
public import P.AdditionalResults.S.SquarefreeConjugateDeterminants
public import P.AdditionalResults.I.InertiaOrbitDiscriminantBounds
public import P.AdditionalResults.F.FinitePlaceAveragesAndBaseChange
public import P.AdditionalResults.P.PrimeHeckePolynomialCongruence
public import P.AdditionalResults.H.HeckeGaloisActionsAndPoleBounds

@[expose] public section

namespace LargeGaloisImages

theorem auxiliary_structure_of_components : ComputableBound := LargeGaloisImages.B.weighted_congruence_bound_of_lift C.ext F.weakHypothesis_holds (LargeGaloisImages.E.auxiliary_result_of_weighted_input Proof10.weighted_matrix_form_construction) A.hecke_reduction_lift

theorem galois_image_input_of_components : GaloisImages2.UniformBoundStatement5 :=
  J.wittLiftWithBasis_holds F.weakHypothesis_holds C.ext A.torsionIntegralDistinct_holds C.conj C.galoisImageCMReduction_holds (D.compatibleCM_of_ext C.conj C.conjugate_matrix_transport C.ext) (D.dual_holds C.conj C.conjugate_matrix_transport)
    (G.chartExponents_holds F.weakHypothesis_holds C.ext C.conj C.conjugate_matrix_transport) (H.quadratic_log_root_discriminant_bound F.weakHypothesis_holds C.ext A.torsionIntegralDistinct_holds C.conj C.conjugate_matrix_transport D.symmDiff_family_bound F.mdiff_of_family auxiliary_structure_of_components)
    (I.compatibility_of_hypotheses F.weakHypothesis_holds C.ext C.conj C.conjugate_matrix_transport G.constrainedValue_holds F.ramanujanSystem_holds auxiliary_structure_of_components)

end LargeGaloisImages
