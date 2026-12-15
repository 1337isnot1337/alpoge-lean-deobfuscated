/- Reading edition
Combines compatible period pairs, complex uniformization, the torsion product identity, a
lattice period lower bound, and the GL2 subgroup dichotomy to obtain a downstream
statement about elliptic curves.
-/

import P.Consequences.M.ModPGaloisRepresentationImage
import P.Consequences.G.GaloisImageAssembly
import P.Consequences.U.UnipotentEigenvectorRigidity
import P.Consequences.N.NonsurjectivePrimeHeightBound
import P.Consequences.N.NonarchimedeanTorsionIntegrality
import P.Consequences.R.ReducedLatticeWeierstrassBounds
import P.Consequences.H.HalfPeriodDerivativeEstimate
import P.Consequences.H.HalfPeriodDiscriminantIdentity
import P.Consequences.H.HalfPeriodComponentAssembly
import P.Consequences.M.MatrixColumnSpaceRank
import P.Consequences.C.ColumnBasisWeierstrassAssembly
import P.Consequences.I.IteratedWeierstrassDerivativePolys
import P.Consequences.D.DerivativePolynomialAssembly
import P.Consequences.S.SubspaceTorsionAuxiliaryEstimates
import P.Consequences.T.TrigInterpolationStripBound
import P.Consequences.D.DiskSamplingMaxBound
import P.Consequences.S.SineProductWeierstrassBounds
import P.Consequences.C.ComplexPigeonholeCombinations
import P.Consequences.T.TranscendenceParameterInequalities
import P.Consequences.E.EllipticHeightEstimateAssembly
import P.Consequences.B.BaseSupportedEliminationInstance
import P.Consequences.C.ComplexEmbeddingHeightEstimate
import P.Consequences.H.HomogenizedPolynomialHeightBound
import P.Consequences.L.LocalToGlobalCoordinateHeights
import P.Consequences.N.NonarchimedeanTorsionRescaling
import P.Consequences.U.UniformizationTorsionCoordinates
import P.Consequences.D.DescentOfTranslatedTorsionPoints
import P.Consequences.T.TorsionCoordinateLocalBounds
import P.Consequences.H.HalfPeriodCubicDerivativeProduct
import P.Consequences.N.NormalizedLatticePeriodEstimates
import P.Consequences.E.EllipticPolynomialValueLowerBound

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData

theorem assemble_uniformization_consequence (hU : CompatiblePeriodPairExists) (hUniformization13 : ComplexUniformization3) (hTorsionProduct2 : GeometricTorsionProductIdentity)
    (hSP : LatticePeriodLowerBound) (hDichotomy11 : GLTwoSubgroupDichotomy) (hD : PrimeToPSubgroupClassification) :
    ExplicitPrimeBoundConjunction := by
  have hBounds : WeierstrassPBounds := weierstrassP_bounds
  have hHalfPeriod : HalfPeriodSecondDerivativeBounds := half_period_derivative_bound
  have hTorsionX : ComplexTorsionXBound := lattice_bound_from_curve hU hUniformization13 hSP hBounds hHalfPeriod
  have hDL : PeriodAndPolynomialValueBounds :=
    EllipticHeightBounds.elliptic_estimate_of_auxiliary_bounds EllipticHeightBounds.complex_embedding_height_bound
      EllipticHeightBounds.log_height_aeval_int_le
      EllipticHeightBounds.height_bound_of_local_bounds
      EllipticHeightBounds.torsion_x_bound_of_integral_case
      EllipticHeightBounds.wp_torsion_of_uniformization
      EllipticHeightBounds.translated_torsion_of_wp_torsion
      EllipticHeightBounds.torsion_coordinate_bounds_of_local
      EllipticHeightBounds.half_period_product_of_uniformization
      EllipticHeightBounds.normalized_period_bounds_of_estimates
      EllipticHeightBounds.elliptic_bounds_of_height_estimates
      hUniformization13 hSP hHalfPeriod torsion_x_integral_bound hTorsionX
  have hAF : AuxiliaryCombinationExists :=
    parameter_choice_assembly strip_interpolation_bound disk_interpolation_bound (sine_product_bounds_of_wp_estimates hBounds) exists_close_digit_combinations
  have hLE : CompatibleTorsionPrimeBound :=
    auxiliary_function_exists hBounds hSP hDL (half_period_consequence hHalfPeriod hDL)
      (column_basis_bound_assembly column_orthonormal_bound hBounds) (derivative_polynomial_assembly exists_iterated_deriv_polys hDL) hAF base_supported_elimination_power
  exact exceptional_prime_bound (galois_image_assembly hU hUniformization13 hTorsionProduct2 (galois_image_reduction hDichotomy11 hD)) hLE
    normalizer_case_excluded

end ArithmeticResults.EllipticTorsionTheory
