/- Reading edition
Assembles inputs for rational pairing arguments and derives a radical bound by adding the
specialized subspace constants at dimensions two and three.
-/

import P.Arithmetic.R.RegularFormFinitenessViaBombieriLang
import P.Arithmetic.L.LogDerivativeValuationTransfer
import P.Arithmetic.S.SchemeSettingImportedConsequences
import P.Vojta.A.AlgebraicLogDerivativeControl
import P.Vojta.S.SimpleRootLogDerivativeEstimate
import P.Vojta.S.SeparatedRootCoefficientEstimates
import P.Vojta.C.CriticalPointAtNearestRootDistance
import P.Arithmetic.I.IntegralFamiliesFromDualBasisBounds
import P.Arithmetic.P.PrimitiveZeroSumRadicalEstimates
import P.Consequences.T.TwoChartRegularTraceDualBasis
import P.Consequences.T.TwoChartIntegralBasisConstruction
import P.Consequences.T.TraceDualityByClearingDenominators
import P.Consequences.R.RegularDifferentialsFromTraceDuality
import P.Roth.C.ComputableSubspaceTheoremAssembly

namespace ArithmeticCore.Deduction2.RationalValues2

theorem pairing_arithmetic_input : RegularFormsPointFiniteness :=
  regular_forms_from_bombieri_lang _ (ArithmeticCore.SchemeSettingConsequences.certificate_search_and_atlas_bounds.2 ArithmeticCore.SchemeSettingConsequences.certificate_search_and_atlas_bounds.1).2.2

theorem pairing_extension_input : LogDerivativeIntegralityUnderAlgebraicity :=
  padic_bound_from_log_deriv_control (ArithmeticCore.V.TensorValuationExtension.algebraic_control_from_root_bounds ArithmeticCore.V.TensorValuationExtension.simple_root_log_derivative_bound ArithmeticCore.V.TensorValuationExtension.separated_root_coeff_bound
    ArithmeticCore.V.TensorValuationExtension.nearest_root_critical_point)

theorem pairing_curve_input : FunctionFieldIntegralDichotomy :=
  integral_dichotomy_from_basis_bounds pairing_extension_input
    (ArithmeticResults.Curves2.integral_basis_to_regular_dual_basis ArithmeticResults.Curves2.exists_two_chart_integral_basis
      ArithmeticResults.Curves2.trace_dual_denominator_bounds)
    ArithmeticResults.Curves2.trace_dual_denominator_bounds (ArithmeticResults.Curves2.differential_basis_of_trace_duality ArithmeticResults.Curves2.trace_dual_denominator_bounds)

open ArithmeticCore.Roth2.Subspace2 in
def importedSubspaceConstant : ℕ → ℕ → ℕ → ℕ :=
  kappa40_2 (importedKappa39 importedKappa41 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor) (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant)

def importedSumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0

theorem radical_constant_of_eq (A : ℕ → ℕ → ℕ → ℕ) : importedSumOfTwoBounds A = A 2 1 0 + A 3 1 0 := rfl

def importedTermsConstant : ℕ := importedSumOfTwoBounds importedSubspaceConstant

theorem pairing_radical_bound : PrimitiveSumRadicalBound importedTermsConstant :=
  Eq.mpr (congrArg PrimitiveSumRadicalBound (radical_constant_of_eq importedSubspaceConstant)) (primitive_radical_bound_of_uniform_zero_sum importedSubspaceConstant ArithmeticCore.Roth2.Subspace2.explicit_kappa40_bound)

end ArithmeticCore.Deduction2.RationalValues2
