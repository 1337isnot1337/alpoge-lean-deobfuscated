import Notes.ClassTorsion.Proof
import Statements.ClassGroupsAndFieldsProved
import Lean

namespace ClassTorsion

open NumberField
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants (fiveExponentialsConstant)

/-- Apply the reading edition of the published theorem. -/
theorem uniform_torsion_bound
    (d l : ℕ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        (fiveExponentialsConstant ((d + 1) * l) n : ℝ) * |(discr K : ℝ)| ^ ε :=
  torsion_le_disc_rpow ClassGroupsProof.published_result d l hl ε hε

end ClassTorsion

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ClassTorsion.one_le_abs_discr,
      ``ClassTorsion.torsion_le_disc_rpow,
      ``ClassTorsion.uniform_torsion_bound] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
