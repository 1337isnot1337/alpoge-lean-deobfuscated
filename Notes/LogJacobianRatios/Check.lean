import Notes.LogJacobianRatios.Proof
import P.Vojta.L.LogJacobianChangeOfDerivations
import Lean

open ArithmeticCore.V.LogJacobianBounds
open ArithmeticCore.V.LogJacobianBounds.ChangeOfDerivations

namespace LogJacobianRatios

-- Project 01 · P.M77983 · lines 15–16
example {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (D : I → Derivation ℚ K K) (u : I → K) :
    logDet (fun i x => D i x) u = logJacobian2 D u := rfl

-- Project 01 · P.M09180 · lines 123–136
theorem derivationScale : type_of% @logJacobian_map_eq_det_mul := by
  intro K _ _ L _ _ ι n I _ _ e D E M h u
  exact scale ι e (fun i x => D i x) (fun i x => E i x) M u (fun k i => h k (u i))

-- Project 01 · P.M09180 · lines 138–151
theorem independentScale : type_of% @det_ne_zero_of_independent_evals := by
  intro K _ _ L _ _ ι n I β _ _ _ e D E M h t hind
  exact scale_ne_zero ι e (fun i x => D i x) (fun i x => E i x) M t (fun k i => h k (t i)) hind

/-- Compare the log matrices of (xy,y/x) and (x,y) in the Euler frame. -/
theorem numerical :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 3]
    A.det = 2 ∧ B.det = 5 ∧ (A * B).det = 10 ∧ (A * B).det / B.det = 2 := by
  norm_num [Matrix.det_mul, Matrix.det_fin_two]

/-- Repeating the first column makes both determinants zero. -/
theorem singular :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; -1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 0]
    B.det = 0 ∧ (A * B).det = 0 ∧ (A * B).det / B.det ≠ A.det := by
  norm_num [Matrix.det_mul, Matrix.det_fin_two]

open Lean in
run_cmd do
  let originals := [``logJacobian_map_eq_det_mul, ``det_ne_zero_of_independent_evals]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in originals ++ [``logDet, ``agreesOn, ``scale, ``scale_ne_zero, ``cross, ``ratio,
      ``derivationScale, ``independentScale, ``numerical, ``singular] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``derivationScale, [``scale]), (``independentScale, [``scale_ne_zero]),
      (``scale, [``Matrix.det_mul]), (``scale_ne_zero, [``LinearIndependent.of_comp]),
      (``cross, [``scale]), (``ratio, [``scale])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    for orig in originals do
      if deps.contains orig then throwError "{name} uses {orig}"

end LogJacobianRatios
