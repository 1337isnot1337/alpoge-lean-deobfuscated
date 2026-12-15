import Notes.HyperplaneCover.Proof
import Statements.EffectiveSubspaceProved
import Lean

namespace HyperplaneCover

open EffectiveSubspace.Arithmetic.Roth.Subspace NumberField

variable {K : Type} [Field K] [NumberField K] {r R : ℕ}

/-- Unfold the published choice of height before applying the product formula. -/
theorem height_identity : VectorHeightIdentity := by
  intro K _ _ n x hx
  rw [affineHeight, relativeLogHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

/-- Apply the reading edition of the published theorem. -/
theorem finite_cover (L : Fin R → Fin r → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) :
    ∃ S : Set (Fin r → K), S.Finite ∧ (∀ z ∈ S, z ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ x : Fin r → K,
        AdmissibleEps ε n L T fI fF x → ∃ z ∈ S, z ⬝ᵥ x = 0 :=
  cover_eps EffectiveSubspaceProof.published_result height_identity L T fI fF hr hF

end HyperplaneCover

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``HyperplaneCover.height_identity,
      ``HyperplaneCover.normals_finite,
      ``HyperplaneCover.logHeight₁_ratio_le,
      ``HyperplaneCover.exists_normal_mem,
      ``HyperplaneCover.cover,
      ``HyperplaneCover.admissible_of_eps,
      ``HyperplaneCover.cover_eps,
      ``HyperplaneCover.finite_cover] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
