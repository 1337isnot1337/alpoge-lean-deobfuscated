/- Reading edition
Assembles lifting and lattice estimates to prove the monodromy statement,
including the existence of invariant complements for invariant subspaces.
-/

import P.PureShimura.M.MainLiftingTheoremAssembly
import P.PureShimura.D.DiscriminantFinitenessInstances
import P.PureShimura.N.NeatAutomorphismsAndDerivationClosure
import P.PureShimura.P.PadicEmbeddingsAndComplements
import P.PureShimura.C.ComplexifiedLieAndComplements
import P.PureShimura.R.RealEigenvalueGradings
import P.PureShimura.S.ScalarExtensionOfLieStructures

theorem PureShimura2.baseMultiplicity.monodromy_semisimplicity_of_auxiliary_input (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (v : PureShimura2.FiniteCoords.Environment) (hStabFixes2 : PureShimura2.StabilizerFixesCentralizerModLevel) (fn : PureShimura2.GaloisTransportOfHomomorphisms) (hAuxGen2 : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer)
    (hk : PureShimura2.LinearGroup.ProjectiveHeightLaws) (pc : PureShimura2.LinearGroup.hasSizeBound) (ne : Nonempty PureShimura2.Scheme2) (hcLe2 : ∀ S, PureShimura2.torsionLevelFromThreeBounds S) : PureShimura2.MonodromySemisimplicity :=
  PureShimura2.baseMultiplicity.monodromy_semisimplicity_of_inputs PureShimura2.baseMultiplicity.AuxiliaryGaloisFields.embeddings_exist PureShimura2.baseMultiplicity.B.embedding_exists PureShimura2.baseMultiplicity.B.neatSubalgebraStatement_holds (PureShimura2.baseMultiplicity.CoordinatePair.grading_implies_complements PureShimura2.baseMultiplicity.CoordinatePair.gradingDecomposition_holds) PureShimura2.baseMultiplicity.AuxiliaryGaloisFields.left_common_of_level_four_rigidity PureShimura2.baseMultiplicity.ThetaNormalization2.thetaNormalization_holds PureShimura2.baseMultiplicity.ThetaNormalization2.totallyRealReduction_holds
    PureShimura2.baseMultiplicity.ThetaNormalization2.uniformDimensionWitnessBound_holds PureShimura2.baseMultiplicity.C.latticeReduction_holds (PureShimura2.baseMultiplicity.C.finiteLatticeClasses_of_inputs gatherAt routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7)
    v hStabFixes2 fn hAuxGen2 hk pc ne hcLe2
