-- Project 04 · P.M93769 · lines 72–84 · adapted
import P.AdditionalResults.U.UniformGeneralTypePointBounds

/-!
Choose one low-degree equation for each proper piece of a cover, then
multiply them. The ambient dominance witness gives a single evaluation
into a field detecting exactly the equations of the ambient set. That
is why the product does not vanish identically on the ambient set.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial Set UniformBounds2.GeneralPosition2
open Coordinates4 (Irred2)
open scoped BigOperators

namespace CoveredSetSeparator

variable {k : Type} [Field k] {N c d : ℕ} {X : Set (Fin N → k)}

def BoundedCover (c d : ℕ) (P X : Set (Fin N → k)) : Prop :=
  ∃ cover : Set (Set (Fin N → k)), cover.encard ≤ c ∧ P ⊆ ⋃₀ cover ∧
    ∀ Z ∈ cover, Irred2 X Z ∧ CutOutInWeight2 d Z ∧ ∀ e, ¬ Dominates2 e Z

private theorem equationSeparatesProperPiece {Z : Set (Fin N → k)}
    (contained : Z ⊆ X) (proper : Z ≠ X) (cutOut : CutOutInWeight2 d Z) :
    ∃ Q : MvPolynomial (Fin N) k, Q.totalDegree ≤ d ∧
      (∃ x ∈ X, eval x Q ≠ 0) ∧ ∀ y ∈ Z, eval y Q = 0 := by
  classical
  obtain ⟨equations, degreeBound, cutOutBy⟩ := cutOut
  have notContained : ¬ X ⊆ Z := fun reverse => proper (contained.antisymm reverse)
  obtain ⟨x, xInX, xOutsideZ⟩ := Set.not_subset.mp notContained
  have someEquationFails : ¬ ∀ Q ∈ equations, eval x Q = 0 :=
    fun allHold => xOutsideZ (cutOutBy.ge allHold)
  by_contra noSeparator
  apply someEquationFails
  intro Q equationOfZ
  by_contra nonzeroAtX
  exact noSeparator ⟨Q, degreeBound Q equationOfZ, ⟨x, xInX, nonzeroAtX⟩,
    fun y inZ => cutOutBy.le inZ Q equationOfZ⟩

private theorem productSurvivesAmbientEvaluation {L : Type} [Field L] [Algebra k L]
    (ξ : Fin N → L) (relations : ∀ Q : MvPolynomial (Fin N) k,
      aeval ξ Q = 0 ↔ ∀ x ∈ X, eval x Q = 0)
    {ι : Type} (indices : Finset ι) (equations : ι → MvPolynomial (Fin N) k)
    (eachSurvives : ∀ i ∈ indices, aeval ξ (equations i) ≠ 0) :
    ∃ x ∈ X, eval x (∏ i ∈ indices, equations i) ≠ 0 := by
  classical
  have productSurvives : aeval ξ (∏ i ∈ indices, equations i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr eachSurvives
  by_contra noWitness
  apply productSurvives
  exact (relations _).mpr fun x inX => by
    by_contra nonzeroAtX
    exact noWitness ⟨x, inX, nonzeroAtX⟩

/-- A cover of bounded size and degree gives one separator of degree at most the product
of those bounds, provided the ambient set dominates and the pieces do not. -/
theorem existsSeparatorFromBoundedCover {P : Set (Fin N → k)}
    (boundedCover : BoundedCover c d P X) (ambientDominates : ∃ e, Dominates2 e X) :
    ∃ Q : MvPolynomial (Fin N) k, Q.totalDegree ≤ c * d ∧
      (∃ x ∈ X, eval x Q ≠ 0) ∧ ∀ x ∈ P, eval x Q = 0 := by
  classical
  obtain ⟨cover, coverBound, coversP, pieces⟩ := boundedCover
  obtain ⟨e, domination⟩ := ambientDominates
  obtain ⟨L, _, _, ξ, -, -, -, exactRelations, -⟩ := id domination
  lift cover to Finset (Set (Fin N → k)) using finite_of_encard_le_coe coverBound
  have chooseEquation (Z : Set (Fin N → k)) (inCover : Z ∈ cover) :
      ∃ Q : MvPolynomial (Fin N) k, Q.totalDegree ≤ d ∧
        aeval ξ Q ≠ 0 ∧ ∀ y ∈ Z, eval y Q = 0 := by
    obtain ⟨⟨⟨_, closedInAmbient⟩, -⟩, cutOut, noDomination⟩ := pieces Z inCover
    have inAmbient : Z ⊆ X := fun x hx => (closedInAmbient.le hx).1
    have proper : Z ≠ X := fun equality => noDomination e (equality.symm ▸ domination)
    obtain ⟨Q, degreeBound, ⟨x, xInX, nonzeroAtX⟩, vanishes⟩ :=
      equationSeparatesProperPiece inAmbient proper cutOut
    exact ⟨Q, degreeBound, fun atZero => nonzeroAtX ((exactRelations Q).mp atZero x xInX), vanishes⟩
  choose! equation degreeBound survives vanishes using chooseEquation
  let separator := ∏ Z ∈ cover, equation Z
  refine ⟨separator, ?_, productSurvivesAmbientEvaluation ξ exactRelations cover equation survives, ?_⟩
  · have size : cover.card ≤ c := by simpa using coverBound
    calc
      separator.totalDegree ≤ ∑ Z ∈ cover, (equation Z).totalDegree := totalDegree_finsetProd _ _
      _ ≤ cover.card * d := Finset.sum_le_card_nsmul _ _ d degreeBound
      _ ≤ c * d := Nat.mul_le_mul_right d size
  · intro x inP
    obtain ⟨Z, inCover, inPiece⟩ := coversP inP
    exact (map_prod _ _ _).trans (Finset.prod_eq_zero inCover (vanishes Z inCover x inPiece))

end CoveredSetSeparator
