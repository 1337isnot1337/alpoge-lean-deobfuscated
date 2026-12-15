import Notes.CurveNorthcott.Proof
import Statements.MordellPlaneCurvesProved
import Lean

namespace CurveNorthcott

open MordellPlaneCurves.Arithmetic

/-- Apply the reading edition of the published theorem. -/
theorem finite_plane_points

    (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) :
    {p : K × K | MvPolynomial.eval ![p.1, p.2] G = 0}.Finite :=
  finite_curve_points MordellCurvesProof.published_result K i G hG

end CurveNorthcott

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CurveNorthcott.logHeight₁_pair_bound,
      ``CurveNorthcott.finite_curve_points_of_bounds,
      ``CurveNorthcott.absoluteLogHeight_coeff_le_coeffHeightBound,
      ``CurveNorthcott.finite_curve_points,
      ``CurveNorthcott.finite_plane_points] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
