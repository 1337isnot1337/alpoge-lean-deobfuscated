import EulerDerivative.Product
import P.Zeta.L.LogDerivDecompositionConstruction
import Lean

open ZetaTheory.AuxiliaryInterpolation.LogDerivDecompositionBuild

example : (type_of% @EulerDerivative.eulerProduct) = (type_of% @log_deriv_euler_product) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EulerDerivative.split, ``EulerDerivative.eulerProduct,
      ``log_deriv_euler_product] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
