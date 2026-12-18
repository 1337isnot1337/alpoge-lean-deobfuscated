/- Reading edition
Combines the analytic, arithmetic and Lie-theoretic inputs to prove monodromy
semisimplicity. The ingredients include neatness, invariant complements,
totally real generators and finiteness of lattice classes.
-/

import P.PureShimura.U.UniformLiftingFromCoreInputs
import P.PureShimura.C.CoordinateEmbeddingsForProducts
import P.PureShimura.G.GaloisTransferAlongScalarExtension
import P.PureShimura.B.BoundedOrbitAssembly
import P.PureShimura.L.LocalApproximationFromThetaBases
import P.PureShimura.I.IntegerBasisAndProjectionBounds
import P.PureShimura.E.EigenvalueAndSpanHeightBounds

set_option autoImplicit false
namespace PureShimura2.baseMultiplicity

theorem monodromy_semisimplicity_of_inputs (em : AllPrimesHaveEmbedding) (unipotentCriterion_holds : neatOfCongruenceModSq) (hu : NeatSubalgebraStatement) (hWiring : SemisimpleComplementStatement) (hLeftCommon : subgroupCountBound) (hRankInput : SplittingStatement) (hColumnTransfer : TotallyRealReductionStatement) (project2 : uniformDimensionWitnessBound) (ap : LatticeReductionStatement) (cl : FiniteLatticeClassesStatement)
    (v : FiniteCoords.Environment) (hStabFixes2 : StabilizerFixesCentralizerModLevel) (fn : GaloisTransportOfHomomorphisms) (hAuxGen2 : LinearGroup.CorrespondenceCommutesWithCentralizer) (hk : LinearGroup.ProjectiveHeightLaws) (pc : LinearGroup.hasSizeBound) (ne : Nonempty Scheme2) (hcLe2 : ∀ S, torsionLevelFromThreeBounds S) : MonodromySemisimplicity :=
  top em unipotentCriterion_holds hu hWiring hLeftCommon ne fun S => have g := group_compatibility_of_lifts v.lv hStabFixes2 S
    ⟨g, mainReduction_holds2 hRankInput hColumnTransfer project2 (galois_transfer_along_extension v.lv fn hAuxGen2) S g (congruenceStatement_holds S (pow_bound_le_counting_bound ap cl S g
      (localShiftPoint v hk pc (FiniteCoords.Ingredients.norm2 v.lv v.ho v.nu) FiniteCoords.Ingredients.minimal_span_bound FiniteCoords.Ingredients.boundedDenominator_holds (hcLe2 S))))⟩

end PureShimura2.baseMultiplicity
