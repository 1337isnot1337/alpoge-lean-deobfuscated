/- Reading edition
Establishes hyperbolic finiteness using finite dimensionality over the base field and
combines height conditions with auxiliary conclusions to derive related arithmetic
results.
-/

import P.Arithmetic.H.HeightAndFinitenessConclusions
import P.Hyperbolicity.V.ValuativeFormsFromHyperbolicityPart2
import P.Hyperbolicity.F.FinitenessOffSpecialSubvarieties
import P.Hyperbolicity.I.InfiniteProjectiveSetsAndVarieties
import P.Hyperbolicity.P.ProjectiveFinitenessAssemblies

namespace ArithmeticCore.Hyperbolic2

theorem height_tail_consequence : finitenessNoEntireCurve :=
  finite_points_of_no_entire_curve ImportedLogarithmicSpecialAck.finite_points_on_open_of_forms infinite_projective_set_variety valuative_forms_of_constant_curves

theorem hyperbolicFinitenessProof : HyperbolicFinite2 := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact height_tail_consequence k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem height_tail_left_consequence : finitenessHyperbolicModulo :=
  finite_points_off_hyperbolic_locus ImportedLogarithmicSpecialAck.finite_points_on_open_of_forms infinite_projective_set_variety left_conclusion

theorem height_tail_final_consequence : finiteOffSpecialSubvarieties := finite_off_special_of_components ImportedLogarithmicSpecialAck.fg_field_density_obstruction infinite_projective_set_variety

end ArithmeticCore.Hyperbolic2
