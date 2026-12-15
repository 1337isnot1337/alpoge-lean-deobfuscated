/- Reading edition
Combines automorphism, Galois transport, matrix bound, torsion, theta and reduction
hypotheses to derive the tangent frame condition and the full source hypotheses for a
scheme with uniform reduction data.
-/

import P.PureShimura.B.BoundedRepresentativesViaValueRigidity
import P.PureShimura.T.TangentFrameFromRepresentatives
import P.PureShimura.M.MainResultAssembly
import P.PureShimura.R.ResidueFieldsAndAutomorphismLifts
import P.PureShimura.P.PolynomialClosureAndApproximation
import P.PureShimura.V.ValuationVectorTransport
import P.PureShimura.P.PowerSeriesAdicCompleteness
import P.PureShimura.C.ComplexEmbeddingWithValuation
import P.PureShimura.M.MainStatementAssemblyFromInputs
import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients

set_option autoImplicit false
namespace PureShimura2.AdicBranch.everyAtom

theorem hCeilLtSize (aut : Siegel2.F.domainAutomorphismProperties) (fn : GaloisTransportOfHomomorphisms) (hStabilizer4 : StabilizerFixesCentralizerModLevel) (m0 : LinearGroup.FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (level2 : Z.uniformGeneralTypeBound) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology)
    (output : LatticeModel.boundedFiberWitnesses) (tor : H.ConditionalRationalTorsionBound) (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (good : hasTranslationInvariantSize.unipotentGrowth) (sep : hasTranslationInvariantSize.TorsionReductionRigidity) (hSize23 : hasTranslationInvariantSize.FixingEndomorphismProperties) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (S : Scheme2)
    (env : LatticeModel.hasUniformReductionData S) (ord : hasTranslationInvariantSize.EigenDecomposition S) : TangentFrameCondition S :=
  have hRepSpec := M.transfer_across_domain_assembly fn m0 (M.rep level2) (M.neat_mem_expSubmonoid hStabilizer4) (M.approx_statement_of_theta_topology cn height_bound_of_offdiag)
  A.tangent_frame_of_bounded_representatives PureShimura2.MainAssembly2.galois_fixed_descent tor instCharPResidue good PureShimura2.MainAssembly2.exists_structure_odd_prime (U.main_of_countable_algebraicClosure output) hRepSpec S (G.cyclotomic_action_of_inputs zilber_pink_of_orthogonal_to_both sep hSize23 fin good S ord) env
    (IsAdStable.localPairing LatticeModel.EtaleLifting.levelSubgroupEtaleReduction_holds aut fn good PureShimura2.MainAssembly2.galois_fixed_descent (U.main_of_countable_algebraicClosure output) PureShimura2.MainAssembly2.G.exists_complex_embedding_valuation U.specialization_lifts_to_automorphism_holds (PureShimura2.MainAssembly2.G.etale_reduction_holds LatticeModel.EtaleLifting.levelSubgroupEtaleReduction_holds) (M.rep level2)
      (M.neat_mem_expSubmonoid hStabilizer4) (M.symplecticMap cn height_bound_of_offdiag) hRepSpec S env)
theorem hLe3 (aut : Siegel2.F.domainAutomorphismProperties) (idealUnit : Siegel2.F.GaloisTransitivity) (guardedPhi : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting) (fn : GaloisTransportOfHomomorphisms) (hStabilizer4 : StabilizerFixesCentralizerModLevel) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (hCombined3 : LinearGroup.IntegralScalingHeightBound)
    (sp : LinearGroup.BoundedSymplecticDiagonalization) (m0 : LinearGroup.FrobeniusNorm) (k : LinearGroup.K) (hIgnore : LinearGroup.MatrixTransportAxioms) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (pc : LinearGroup.hasSizeBound) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (inducedMap : LinearGroup.PairedLeafTransport) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds)
    (level2 : Z.uniformGeneralTypeBound) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (tor : H.ConditionalRationalTorsionBound) (padicMatrixToComplex : FiniteGrowthAlgebra.JordanSl2Decomposition) (hc : Lie.Comparison2) (fix_advice : Lie.boundedFullFrameExists) (hundred_le_lam : Top.boundedCommonFieldExtension)
    (up : Top.DimensionUltraproduct) (ext : Top.rationalEmbeddingExtension) (exists_integral_conjugate : BinaryPolynomial2.CartanConjugacy) (output : LatticeModel.boundedFiberWitnesses) (primeSubspace : SourceHypotheses.uniformPrimeForSubspacePoints) (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (good : hasTranslationInvariantSize.unipotentGrowth) (sep : hasTranslationInvariantSize.TorsionReductionRigidity)
    (hSize23 : hasTranslationInvariantSize.FixingEndomorphismProperties) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (ty : hasTranslationInvariantSize.FiniteTorsionRelationLattices) (S : Scheme2) (env : LatticeModel.hasUniformReductionData S) (ord : hasTranslationInvariantSize.EigenDecomposition S) (relativeMass : PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S) : SourceHypotheses.UnipotentClosureVanishing S :=
  HasPairedFlagTransfer.K.hLe3 hc fix_advice ext hundred_le_lam up padicMatrixToComplex exists_integral_conjugate guardedPhi sp zilber_pink_of_orthogonal_to_both hStabilizer4 primeSubspace instCharPResidue fin good hSize23 ty (HasPairedFlagTransfer.K.galois_transport_of_inputs idealUnit hCombined3 overflow_le_bucket_capacity minLie sp m0 k hIgnore height_bound_of_offdiag pc productCompatibility_holds inducedMap zilber_pink_of_orthogonal_to_both fn) S relativeMass
    (hCeilLtSize aut fn hStabilizer4 m0 zilber_pink_of_orthogonal_to_both level2 cn ch output tor instCharPResidue good sep hSize23 fin S env ord)

end PureShimura2.AdicBranch.everyAtom
