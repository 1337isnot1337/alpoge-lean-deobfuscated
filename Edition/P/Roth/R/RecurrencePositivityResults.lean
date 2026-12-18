/- Reading edition
Combines imported class form, threshold, window, stability, and multiplicity results into
a seven part conjunction. The remaining theorems project out its parts. Nothing new is
proved here beyond that assembly. The name `classFormCountProof` states a multiplicity
bound, not a count. The name `dominantDegreeZeroNonnegativityDeciders` states dominant degree zero
decisions.
-/

import P.Roth.M.MainClassificationFromInputs
import P.Roth.E.EffectiveSignThreshold
import P.Roth.O.OscillatingNegativityWindows
import P.Roth.M.MultiplicitySixEffectiveNegativity
import P.Roth.C.CriticalClassParameterBounds
import P.Roth.E.EffectiveStableThreshold
import P.Roth.E.EffectiveAlgebraicDataBound

namespace ArithmeticCore.Roth2.Positivity2

theorem class_forms_and_positivity :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧ PositivityStableOrOscillating2 ∧
      DominantDegreeZeroDecisions ∧ PositivityTame2 ∧ NonnegativityUpToOrderFive :=
  have hClassFormBounds : ClassFormCanonical := transfer_class_form_bounds exp_poly_coefficients_unique class_form_decomposition_exists
  have hThreshold : ComputableSignAgreementThreshold := sign_threshold_effective hClassFormBounds algebraic_data_bound_effective
  have hWindow : OscillatingWindowEffective := oscillating_window_effective exp_poly_coefficients_unique hClassFormBounds algebraic_data_bound_effective hThreshold
  classification_of_effective_inputs hThreshold stable_threshold_effective hWindow (mult_six_negative_witness_computable hThreshold hWindow critical_class_parameters_computable)

theorem classFormExistenceProof : ClassFormExists2 := class_forms_and_positivity.1

theorem classFormCountProof : ClassMultiplicityBound := class_forms_and_positivity.2.1

theorem effectiveSignThresholdProof : ComputableSignAgreementThreshold := class_forms_and_positivity.2.2.1

theorem stableOrOscillatingPositivityProof : PositivityStableOrOscillating2 := class_forms_and_positivity.2.2.2.1

theorem dominantDegreeZeroNonnegativityDeciders : DominantDegreeZeroDecisions := class_forms_and_positivity.2.2.2.2.1

theorem tamePositivityProof : PositivityTame2 := class_forms_and_positivity.2.2.2.2.2.1

theorem nonnegativity_up_to_order_five : NonnegativityUpToOrderFive := class_forms_and_positivity.2.2.2.2.2.2

end ArithmeticCore.Roth2.Positivity2
