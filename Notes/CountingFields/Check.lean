import Notes.CountingFields.Proof
import Statements.ClassGroupsAndFieldsProved
import Lean

namespace CountingFields

open NumberField Module
open ClassGroupsAndFields.CountingFields

/-- Apply the reading edition of the published theorem. -/
theorem uniform_counting_bounds
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ X : ℝ, 1 ≤ X →
        Set.Finite {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ∧
        (Set.ncard {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} : ℝ)
          ≤ C * X ^ (1 + ε)) ∧
      (∀ a : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
        Set.Finite {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, index K σ = 0 ∨ a ≤ index K σ} ∧
        (Set.ncard {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, index K σ = 0 ∨ a ≤ index K σ} : ℝ)
          ≤ C * X ^ (1 / (a : ℝ) + ε)) :=
  nearlyLinear_and_malleUpper ClassGroupsProof.published_result d ε hε

end CountingFields

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``CountingFields.bound_mono_exponent,
      ``CountingFields.nearlyLinear_and_malleUpper,
      ``CountingFields.uniform_counting_bounds] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
