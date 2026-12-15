/- Reading edition
Derives the main theorem from the hypothesis that every sufficiently divisible level
admits a growth function with constant bounded by an iterated exponential of the level.
-/

import P.AdditionalResults.E.ExplicitTowerBoundsSummary
import P.SpecialSubvarieties.T.ThetaEstimatesToAnalyticCurves
import P.SpecialSubvarieties.S.SymmetrizedExtendedPeriodMatrix
import P.SpecialSubvarieties.B.BlockPeriodMatrixParametrization
import P.SpecialSubvarieties.T.ThetaQuotientDifferentialClosure
import P.SpecialSubvarieties.Z.ZeroCountingViaPerturbationAndCharts
import P.SpecialSubvarieties.M.MixedThetaParametrizationConstruction

set_option autoImplicit false
namespace ZilberPink3.C
open GrowthBounds.P

theorem main_of_growth_bound (h : ∀ g M, logT 5 g M → GrowthBounds.Good g M (GrowthBounds.E 20 M)) : CountingToAnalyticCurve :=
  analytic_curve_of_theta_inputs BoundedResidueBasisDegree.exists_int_lift_of_reduction BoundedFrobeniusPrime.selectCoordinateBlock (ThetaDifferentialClosure.thetaDifferentialClosure_proof profileMoment (thetaDecomposition_holds profileMoment) theta_quartic_addition_holds theta_tail_estimate quartic_theta_moment_degree_bound ThetaSeriesAnalyticDerivative.theta_series_analytic_derivative) TaggedLimitProperty.ultralimitFiltration
    (EffectiveThetaRepresentationBound.mixed_parametrization_from_inputs profileMoment (thetaDecomposition_holds profileMoment) theta_tail_estimate GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound GrowthBounds.RegularZeroBounds.scheme_class_from_zero_bound GrowthBounds.RegularZeroBounds.complex_degree_closure_rules) h

end ZilberPink3.C
