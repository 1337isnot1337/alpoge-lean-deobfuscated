/- Reading edition
Assumes `hW : EffectiveHeights.ComputableHeightAndCountBounds`. It proves
`effective_atlas_and_height_bounds`, namely `CertificateSearchTotal` and
`EffectiveAtlasAndHeightBounds h` for every `h`, by assembling imported certificate, Jacobian-
chart, encoding, valuation-cover, pluriform and divisorial-regularity, and growth results
through `certificate_totality_and_bounds`. It then proves `bombieri_lang_of_computable_bounds :
ImportedBombieriLang` by applying `bombieri_lang_of_chart_height` to the chart-height component
of that result.
-/

import P.Vojta.C.ChartCoverFromCertificate
import P.Vojta.F.FiniteJacobianChartValuationCover
import P.Vojta.B.BoundedAtlasFromEncodedCertificates
import P.Vojta.B.BombieriLangFromChartHeightBounds
import P.Vojta.C.ChartHeightReductionProof
import P.Vojta.S.SubalgebraDimensionBoundByTrdeg
import P.Vojta.J.JacobianMinorAtRegularPoint
import P.Vojta.J.JacobianInverseIntegrality
import P.Vojta.P.PrimitiveRecursiveCertificateChecker
import P.Vojta.S.SignedPolynomialEncodingCorrectness
import P.Vojta.C.ComputableLeastCertificateSums
import P.Vojta.E.EncodingGrowthBounds
import P.Vojta.C.CertificateSearchAndImportedBounds
import P.Vojta.P.PolynomialPresentationSearch
import P.Vojta.M.MonicFactorCertificateCompleteness
import P.Vojta.J.JacobianChartDifferentialExpansion
import P.Vojta.V.ValuationCoversFromSmoothProperModels
import P.Vojta.T.TranscendenceDegreeOverRationals
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms
import P.Vojta.L.LocalPluriFormGenerator
import P.Vojta.B.BombieriLangReductionAssembly
import P.Vojta.R.RegularDomainsAreIntegrallyClosed
import P.Vojta.H.HeightOneTestForLocalMembership
import P.Vojta.H.HeightOneLocalizationsAreDivisorial
import P.Vojta.P.PluriFormSpanningRegularity
import P.Vojta.D.DivisorialRegularityReductionProof
import P.Vojta.A.AssembledLogJacobianBounds
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.C.ComputabilityOfGrowthAmplification
import P.Vojta.P.PrimitiveElementSizeBounds
import P.Arithmetic.C.ComputableGrowthBoundsAssemblyPart2

namespace ArithmeticCore.V.SchemeSetting2

theorem effective_atlas_and_height_bounds (hW : EffectiveHeights.ComputableHeightAndCountBounds) :
    CertificateSearchTotal ∧ ∀ h, EffectiveAtlasAndHeightBounds h :=
  certificate_totality_and_bounds signed_polynomial_correctness primrec_encoded_certificate_check computable_certificate_bound
    (jacobian_chart_cover_reduction (jacobian_minor_nonvanishing subalgebra_krullDim_le_trdeg)
      jacobian_inverse_integral)
    (certificate_search_complete (polynomial_presentation_search signed_polynomial_correctness))
    certificate_bound_reduction encoding_bound_reduction bounded_atlas_reduction_holds jacobian_chart_differential_expansion
    chart_height_reduction valuation_cover_by_algebras ArithmeticCore.V.LogJacobianBounds.finite_dual_derivations_exist trdeg_over_rational
    rational_derivation_basis pluriform_evaluation_of_basis
    (divisorial_regularity_of_height_one regular_implies_normal height_one_reduction
      height_one_divisorial local_form_generator forms_regular_univ
      divisorial_regularity_reduction)
    local_form_generator ArithmeticCore.V.Vojta.growth_closure_properties_hold ArithmeticCore.V.Vojta.computable_amplify_growth
    ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.intermediate_growth_bound ArithmeticCore.V.Vojta.Field.generator_bound_holds hW

theorem bombieri_lang_of_computable_bounds (hW : EffectiveHeights.ComputableHeightAndCountBounds) : ImportedBombieriLang :=
  have h := effective_atlas_and_height_bounds hW
  bombieri_lang_of_chart_height _ (h.2 h.1).2.2

end ArithmeticCore.V.SchemeSetting2
