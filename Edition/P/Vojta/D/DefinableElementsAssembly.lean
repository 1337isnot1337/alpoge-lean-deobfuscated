/- Reading edition
Assembles the definable elements statement from graded existence lemmas, deriving
membership and equality clauses from the logic, degree and initial exponent hypotheses.
-/

import P.Vojta.D.DefinableFunctionFieldClosure
import P.Vojta.G.GradedFamilyExistentialDefinability
namespace ArithmeticCore.Vojta

theorem definable_elements_statement_holds : DefinableElementsStatement := fun hD hT hSpec _ hP hR =>
  { el := fun hC initialExponent hy => GradedExistence.definableFunction_fromCoeffs hD hT hP hR hC initialExponent hy
    eq := fun hC hφ hψ => GradedExistence.definable_eq_of_definableFunctions hD hT hP hR hC hφ hψ
    const := fun hC ha => GradedExistence.definableFunction_algebraMap hD hT hP hR hC ha
    gen := fun j hC => GradedExistence.definableFunction_coord hD hT hP hR hC j
    add := fun hC hφ hψ => GradedExistence.definable_family_add hD hT hSpec hP hR hC hφ hψ
    mul := fun hC hφ hψ => GradedExistence.definable_family_mul hD hT hSpec hP hR hC hφ hψ
    inv := fun hC hφ => GradedExistence.definable_family_inv hD hT hSpec hP hR hC hφ
    graph := fun hC heShift he h => GradedExistence.definable_of_bounded_graph hD hT hP hR hC heShift he h
    ex := fun e hC heShift hb h => GradedExistence.definable_exists_of_bounded_witness hD hT hP hR hC e heShift hb h }

end ArithmeticCore.Vojta
