/- Reading edition
Combines geometric inputs with the finite orbit result to obtain parameter and mass
invariance, curve base change, and the equivalence of section heights with polar form
bounds.
-/

import P.Curves.C.ComplexBranchesOfFunctionFields
import P.Curves.H.HeightStatementTranslations
import P.Curves.L.LaurentDerivativeDifferentials
import P.Curves.C.CurveBaseChangeFunctionFields
import P.Curves.C.CurvePointsAndExpansionsUnderBaseChange
import P.Curves.I.IntegralClosureUnderAlgebraicBaseChange
import P.Curves.L.LaurentExpansionBaseChange
import P.Curves.U.UniformizerSeparatingParameters
import P.Curves.L.LocalGeneratorsOfKaehlerDifferentials
import P.Curves.V.ValuationSubringExtensionStep
import P.Curves.C.ComplexFiberSumChangeOfVariables
import P.Curves.C.ComplexPointMassViaEmbeddings
import P.Curves.E.EmbeddingMassIntegralIdentities
import P.Curves.L.LaurentExpansionVanishingOrders
import P.Curves.L.LaurentExpansionsOfRegularPluriforms
import P.Curves.O.OneDimensionalBasisBijection
import P.Curves.R.RationalCentresAndResidueDegrees
import P.Curves.L.LaurentDerivativeOrderEstimates
import P.Curves.P.ProductFormulaPluriforms
import P.Curves.C.ComplexEmbeddingLocalCharts
import P.Curves.P.PairDictionaryExports

namespace ArithmeticCore.SmoothCurveData

theorem curve_geometry_inputs : SectionHeightReductions where
  alpha3 := complex_branches_of_jacobian
  beta3 := complex_embedding_charts
  gamma9 := integral_change_of_pointwise_data
  delta9 := mass_formula_of_orbits
  epsilon5 := one_dimensional_spaces
  zeta5 := jacobian_deriv_bounds_proof
  eta3 := mass_identity
  theta5 := valuation_extension_step_proof
  iota := local_differential_generators
  kappa44 := laurent_derivative_chart_estimates
  lambdaData := polar_expansion_of_regularity
  mu4 := laurent_expansion_properties
  nu5 := closure_base_change_of_finite_orbits
  xi2 := base_change_expansion_proof
  omicron := base_change_curve_proof
  piData := rational_centres_of_jacobian
  rho9 := expansion_assembly_proof
  sigma3 := curve_base_change_from_expansions
  tau6 := height_identity_proof
  upsilon := height_statement_equivalences

theorem curve_height_properties : SectionHeightResults := curve_geometry_inputs.top (all_ingredients.second_effective_companion (curve_construction_steps.before curve_prerequisites_assembly))

theorem parameter_and_mass_invariance : ParameterAndMassInvariance := curve_height_properties.parameter_and_mass_invariance

theorem curve_base_change_properties : CurveBaseChangeProperties2 := curve_height_properties.curve_base_change_properties

theorem section_height_iff_polar_forms : SectionHeightIffPolarForms := curve_height_properties.section_height_iff_polar_forms

end ArithmeticCore.SmoothCurveData
