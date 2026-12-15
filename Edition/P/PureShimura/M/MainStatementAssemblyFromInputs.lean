/- Reading edition
Combines a long list of algebraic, analytic and arithmetic input hypotheses for a given
scheme into a single conclusion, acting as the top-level assembly lemma of the
development.
-/

import P.PureShimura.T.TensorPowerMatrixRepresentations
import P.PureShimura.P.PadicMatrixReductionAssembly
import P.PureShimura.G.GaloisTransportAndSemisimpleComplements
import P.PureShimura.O.OrbitReflectionAlongEmbeddings
import P.PureShimura.U.UnipotentClosureFromTwistProof
import P.PureShimura.C.CartanMinusculeWeightUniqueness
import P.PureShimura.P.PairedFlagTransferProof

set_option autoImplicit false
namespace PureShimura2.HasPairedFlagTransfer.K

theorem hLe3 (hc : Lie.Comparison2) (fix_advice : Lie.boundedFullFrameExists) (ext : PureShimura2.Top.rationalEmbeddingExtension) (hundred_le_lam : Top.boundedCommonFieldExtension) (up : Top.DimensionUltraproduct) (padicMatrixToComplex : FiniteGrowthAlgebra.JordanSl2Decomposition) (exists_integral_conjugate : BinaryPolynomial2.CartanConjugacy)
    (guardedPhi : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting) (sp : LinearGroup.BoundedSymplecticDiagonalization) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (hStabilizer4 : StabilizerFixesCentralizerModLevel) (primeSubspace : SourceHypotheses.uniformPrimeForSubspacePoints) (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (goodPrimes : hasTranslationInvariantSize.unipotentGrowth)
    (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (ty : hasTranslationInvariantSize.FiniteTorsionRelationLattices) (progression2 : galoisDataTransportAlongEmbeddings) (S : Scheme2) (hIgnore : PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S) (h : AdicBranch.TangentFrameCondition S) : SourceHypotheses.UnipotentClosureVanishing S :=
  frobeniusVanishing_proof S (derivation_kernel_bound sp zilber_pink_of_orthogonal_to_both hStabilizer4 primeSubspace (lieComparison_holds hc) progression2 (derivation_kernel_of_local_constancy instCharPResidue fin zilber_pink_of_orthogonal_to_both) (mainTheorem_of_extension ext sp hc fix_advice Lie.minuscule_abelian_dichotomy hundred_le_lam up (lieComparison_holds hc) boundedModelEmbedding
    (wittVariables exists_integral_conjugate (lieComparison_holds hc) jet_row_reconstruction_of_inputs) LT.M.condition_top) S (mainReduction_holds fin ty neat_of_congruent_two_p jacobian_det_ne_zero_of_relations (powerSumRealizability_of_residueLifting guardedPhi) (lieComparison_holds hc) rep (neat_mem_expSubmonoid padicMatrixToComplex) weightLevelSet (derivation_kernel_of_local_constancy instCharPResidue fin zilber_pink_of_orthogonal_to_both) S
      (period_matrices_of_integral_pairing zilber_pink_of_orthogonal_to_both idealUnit fin goodPrimes neat_of_congruent_two_p (neat_mem_expSubmonoid padicMatrixToComplex) S hIgnore) h))

end PureShimura2.HasPairedFlagTransfer.K
