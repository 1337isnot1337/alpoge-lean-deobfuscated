/- Reading edition
Combines finiteness results for differential forms with
a density obstruction and projective finiteness to obtain
finiteness of points outside the special subvarieties.
-/

import P.Arithmetic.H.HeightAndFinitenessConclusions
import P.Hyperbolicity.V.ValuativeFormsFromHyperbolicity
import P.Hyperbolicity.F.FinitenessOffSpecialSubvarieties
import P.Hyperbolicity.I.InfiniteProjectiveSetsAndVarieties
import P.Hyperbolicity.P.ProjectiveFinitenessAssemblies

namespace ArithmeticCore.Hyperbolic2

theorem finiteness_of_no_entire_curve : finitenessNoEntireCurve :=
  finite_points_of_no_entire_curve ImportedLogarithmicSpecialAck.finite_points_on_open_of_forms infinite_projective_set_variety valuative_forms_of_constant_curves

theorem hyperbolicFinitenessProof : HyperbolicFinite2 := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact finiteness_of_no_entire_curve k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem finiteness_hyperbolic_modulo : finitenessHyperbolicModulo :=
  finite_points_off_hyperbolic_locus ImportedLogarithmicSpecialAck.finite_points_on_open_of_forms infinite_projective_set_variety left_conclusion

theorem finite_off_special_subvarieties : finiteOffSpecialSubvarieties := finite_off_special_of_components ImportedLogarithmicSpecialAck.fg_field_density_obstruction infinite_projective_set_variety

end ArithmeticCore.Hyperbolic2
