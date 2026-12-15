import Notes.SeparatingDifferentials.Proof
import P.AbelianHeights.D.DifferentialsOfSeparatingBases
import Lean

open ArithmeticCore.AbelianHeights2 KaehlerDifferential

namespace SeparatingDifferentials

-- Project 01 · P.M60496 · lines 29–34 · supply the two inputs of the source theorem
theorem fromSource : SeparatingBasisDifferentials :=
  deriv_basis_of_separating_basis deriv_independent_and_spanning deriv_basis_of_separable_extension

-- Recover the same conclusion from the explicit basis in the teaching proof.
theorem fromCoordinates : type_of% @fromSource := by
  intro k K _ _ _ g x hx
  obtain ⟨b, hb⟩ := coordinateBasis hx
  simp_rw [← hb]
  exact ⟨b.linearIndependent, b.span_eq⟩

/-- In two coordinates the product rule determines both coefficients uniquely. -/
theorem productCoefficients {k K : Type} [Field k] [Field K] [Algebra k K]
    {x : Fin 2 → K} (hx : IsSeparatingTranscendenceBasis k x) (a : Fin 2 → K)
    (ha : ∑ i, a i • D k K (x i) = D k K (x 0 * x 1)) :
    a = ![x 1, x 0] := by
  apply (uniqueExpansion hx _).unique ha
  rw [Fin.sum_univ_two, Derivation.leibniz, add_comm]
  rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``coordinateBasis, ``uniqueExpansion, ``notPower, ``fromSource,
      ``fromCoordinates, ``productCoefficients] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"

end SeparatingDifferentials
