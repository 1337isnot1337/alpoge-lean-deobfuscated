/- Reading edition
The local estimate and prime lifts give uniform selection. The two-stage argument then proves
rational abc and its log gap bound together. A separate call gives abc over number fields.
-/

import P.PrimeSelection.P.PrimeSelectionAndExplicitAbcBounds
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssembly
import P.PrimeSelection.E.ExplicitCertificateCoefficientGrowth
import P.Arithmetic.P.PrimeParameterLiftFamily
import P.Abc.A.AuxiliaryPolynomialDerivativeCertificates
import P.Abc.R.RadicalContradictionViaWittEvaluation
import P.Abc.F.FirstStageCertificateWeightBounds
import P.Abc.L.LocalJetAndRelationSubstitutionWeights
import P.Abc.W.WittCoordinateSubstitutionConstruction
import P.Abc.S.SingleCoordinateWittFactorMembership
import P.Abc.S.SecondStageWeightProductReduction
import P.Abc.T.TripleAndRelationPolynomialBounds
import P.Abc.C.CoprimePowerDecompositionByValuations
import P.Abc.R.RadicalAndLogarithmicPointWeights
import P.Abc.T.TwoVariableWittEmbeddingTransfer
import P.Abc.T.TripleLogarithmGapReduction
import P.Abc.R.RadicalThresholdTowerReduction
import P.Abc.C.CertificateParameterAdmissibility
import P.Abc.R.RadicalBoundChainAssembly
import P.Abc.D.DyadicBalanceNumericalEstimates
import P.Abc.C.CertificateSizeExponentialBound

namespace ArithmeticCore
open AbcCriteria in
theorem PrimeBounds.abc_and_gap : StatementData.RationalAbcInequality ∧ StatementData.AbcLogarithmicGap :=
  PrimeBounds.combine_abc_estimates @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts
    (ArithBounds.Abc.TwoStageMethod.large_case_of_prime_selection
      ArithBounds.Abc.TwoStageMethod.dyadic_balance
      ArithBounds.Abc.TwoStageMethod.parameters_admissible
      (ArithBounds.Abc.TwoStageMethod.certificate_of_elimination
        AuxiliaryPolynomials.auxiliary_polynomial PolynomialElimination.elim)
      (ArithBounds.Abc.TwoStageMethod.log_radical_bound_of_second_stage
        ArithBounds.Abc.TwoStageMethod.relation_and_factor_bounds
        (ArithBounds.Abc.TwoStageMethod.point_and_weights_of_coprime_powers
          ArithBounds.Abc.TwoStageMethod.factorization_data)
        (ArithBounds.Abc.TwoStageMethod.second_stage_membership
          ArithBounds.Abc.TwoStageMethod.weight_transfer
          (ArithBounds.Abc.TwoStageMethod.first_stage_membership
            ArithBounds.Abc.TwoStageMethod.weight_transfer
            (ArithBounds.Abc.TwoStageMethod.factor_membership
              ArithBounds.Abc.TwoStageMethod.coordinate_substitution
              ArithBounds.Abc.TwoStageMethod.substitution_weights)))))
    ArithBounds.Abc.TwoStageMethod.instanceSize_bound
    ArithBounds.Abc.TwoStageMethod.abc_of_log_radical_bound
    ArithBounds.Abc.TwoStageMethod.logGap_of_bounded_cutoffs

theorem PrimeBounds.uniform_selection :
    AbcCriteria.UniformBound PrimeSelectionVanishing (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth) :=
  PrimeBounds.uniform_prime_selection_bound @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts

theorem rational_abc : StatementData.RationalAbcInequality := PrimeBounds.abc_and_gap.1

theorem logarithmic_gap : StatementData.AbcLogarithmicGap := PrimeBounds.abc_and_gap.2

theorem explicit_number_field_abc : StatementData.NumberFieldAbcDoubleTower :=
  PrimeBounds.number_field_abc_of_coefficient_bound @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts PrimeBounds.explicit_coefficient_bound

end ArithmeticCore
