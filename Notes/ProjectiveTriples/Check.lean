import Notes.ProjectiveTriples.Proof
import P.PrimeCoordinates.T.TripleTransitivityOnProjectiveLine
import P.PrimeCoordinates.P.ProjectiveLineTripleTransitivity
import Lean.Util.CollectAxioms

open AuxiliaryTheory.PrimeCoordinates.ProjectiveLineAction

universe u

-- Compare the functions, then compare the types of all nine theorems.
example : @ProjectiveTriples.rep = @rep := rfl
example : @ProjectiveTriples.bracket = @wedge2 := rfl

example : (type_of% @ProjectiveTriples.rep_infty.{u}) = (type_of% @rep_infty.{u}) := rfl
example : (type_of% @ProjectiveTriples.rep_coe.{u}) = (type_of% @rep_coe.{u}) := rfl
example : (type_of% @ProjectiveTriples.bracket_eq_zero_iff.{u}) =
    (type_of% @cross_rep_eq_zero_iff.{u}) := rfl
example : (type_of% @ProjectiveTriples.bracket_smul.{u}) = (type_of% @cross_smul_left.{u}) := rfl
example : (type_of% @ProjectiveTriples.bracket_mulVec.{u}) = (type_of% @cross_mulVec.{u}) := rfl
example : (type_of% @ProjectiveTriples.image_rep.{u}) =
    (type_of% @exists_mulVec_rep_eq_smul.{u}) := rfl
example : (type_of% @ProjectiveTriples.image_of_rep.{u}) =
    (type_of% @smul_eq_of_mulVec_rep.{u}) := rfl
example : (type_of% @ProjectiveTriples.from_standard.{u}) =
    (type_of% @exists_gl_map_infty_zero_one.{u}) := rfl
example : (type_of% @ProjectiveTriples.map_triple.{u}) =
    (type_of% @exists_gl_map_three_points.{u}) := rfl

-- Project zeros · P.M55535 · lines 66–91. This version divides both columns by
-- the same determinant. The two resulting existence statements agree.
open AuxiliaryTheory.PrimeCoordinates

example : (type_of% @ProjectiveTriples.from_standard.{u}) =
    (type_of% @ProjectiveLine4.exists_gl_map_infty_zero_one.{u}) := rfl
example : (type_of% @ProjectiveTriples.map_triple.{u}) =
    (type_of% @ProjectiveLine4.exists_gl_map_three_points.{u}) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ProjectiveTriples.rep, ``rep, ``ProjectiveTriples.bracket, ``wedge2,
      ``ProjectiveTriples.rep_infty, ``rep_infty, ``ProjectiveTriples.rep_coe, ``rep_coe,
      ``ProjectiveTriples.bracket_eq_zero_iff, ``cross_rep_eq_zero_iff,
      ``ProjectiveTriples.bracket_smul, ``cross_smul_left,
      ``ProjectiveTriples.bracket_mulVec, ``cross_mulVec,
      ``ProjectiveTriples.image_rep, ``exists_mulVec_rep_eq_smul,
      ``ProjectiveTriples.image_of_rep, ``smul_eq_of_mulVec_rep,
      ``ProjectiveTriples.from_standard, ``exists_gl_map_infty_zero_one,
      ``ProjectiveTriples.map_triple, ``exists_gl_map_three_points,
      ``ProjectiveLine4.exists_gl_map_infty_zero_one, ``ProjectiveLine4.exists_gl_map_three_points,
      ``ProjectiveTriples.scaled_sum] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
