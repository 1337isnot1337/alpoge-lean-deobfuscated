/- Reading edition
Combines Hasse bounds, Hecke coset permutations, level-divisibility and Eisenstein
characterizations to derive weighted radical divisibility of the level, then adds period
and L-series inputs to obtain period bounds.
-/

module
public import P.Consequences.G.GammaZeroCuspFormLevelDescent
public import P.Consequences.G.GammaZeroShearGeneration
public import P.Consequences.H.HeckeRelationLevelLowering
public import P.Consequences.U.UpEigenvaluePrimeSquareExclusion
public import P.Consequences.R.ResidueClassProjectionOfCuspForms
public import P.Consequences.S.ShearFourierProjectionModularity
public import P.Consequences.W.WeightTwoHeckeCoefficientFormula
public import P.Consequences.H.HeckeOperatorShearCommutation
public import P.Consequences.R.ResidueClassFourierProjection
public import P.Consequences.H.HeckeActionOnShearProjections
public import P.Consequences.P.PrimitiveShearEigenvalueReduction
public import P.Consequences.G.GammaOneEisensteinRepresentation
public import P.Consequences.S.ScaledEisensteinShearExpansions
public import P.Consequences.S.ShearEigenvalueFromEisensteinExpansions
public import P.Consequences.M.MinimalLevelFromShearConstraints
public import P.Consequences.M.MinimalLevelOfFrickeEigenforms
public import P.Consequences.F.FrickeModularityToPeriodBounds

@[expose] public section

namespace ArithmeticResults

theorem minimal_level_dvd_weighted_radical_mul (hTraceReduction2 : primeTraceReductionBounds) (hFrobInput : PrimePowerCosetPermutation)
    (hPrimeDvdLevel : PrimeDividesLevelOfRecurrence) (hPrimeAux13 : GammaOneEisensteinCharacterization) : MinimalLevelDividesWeightedRadicalMul :=
  have hDescent := hecke_relation_lowers_level level_descent_of_gamma_zero_invariance gamma_zero_shear_generation hFrobInput
  have hExclusion := up_prime_square_exclusion_reduction level_descent_of_gamma_zero_invariance gamma_zero_shear_generation
  have hType := shear_projection_modularity_reduction residue_class_cusp_form_exists
  have hTypeResult := hecke_shear_projection_reduction hecke_coeff_formula_and_uniqueness hecke_shear_commutation
    residue_class_series_eq_slash_average hType
  level_bound_from_shear_eigenvalues hTraceReduction2 hDescent hExclusion residue_class_cusp_form_exists
    (primitive_shear_eigenvalue_reduction hType hTypeResult hDescent hExclusion hPrimeDvdLevel level_descent_of_gamma_zero_invariance
      gamma_zero_shear_generation)
    (shear_eigenvalue_from_expansions (eisenstein_representation_reduction hPrimeAux13) scaled_eisenstein_shear_expansions)

theorem abc_modularity_to_period_bounds (hTraceReduction2 : primeTraceReductionBounds) (hFrobInput : PrimePowerCosetPermutation)
    (hPrimeDvdLevel : PrimeDividesLevelOfRecurrence) (hPrimeAux13 : GammaOneEisensteinCharacterization) (hPeriodPair3 : CompatiblePeriodPairExists)
    (hWeierstrassL2 : WeierstrassLFunction) (hRadicalDvd4 : weightedRadicalDividesLevel) (hRealPeriod3 : RealPeriodLowerBound)
    (hModDegree : modularDegreeBoundOfAbc) (hGenHeight : AbcImpliesEllipticLSeriesBounds) : AbcModularityToPeriodBounds := fun hDom hMod =>
  modularity_to_period_bounds hPeriodPair3 hWeierstrassL2 minimal_level_of_fricke_eigenform hRadicalDvd4
    (minimal_level_dvd_weighted_radical_mul hTraceReduction2 hFrobInput hPrimeDvdLevel hPrimeAux13) hRealPeriod3 (hGenHeight hDom).2.2.2
    (hModDegree hDom) (hGenHeight hDom).1 hMod

end ArithmeticResults
