import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A tuple with exactly the relations of an irreducible family

Let `Z` be a nonempty family of tuples over a field. Collect the
polynomials vanishing at every point of `Z` into an ideal `I`. The
factor test says that if a product vanishes throughout `Z`, then one
factor vanishes throughout `Z`. This makes `I` prime; nonemptiness
makes it proper because the constant polynomial `1` is never zero.

In the residue field at `I`, take the images of the coordinate
variables. Evaluating a polynomial at these images agrees with its
canonical map into the residue field: both maps agree on variables
and coefficients. The kernel of that map is exactly `I`.

The resulting tuple can live over an extension of the base field.
It need not be a point of `Z`, and the assertion does not require
`Z` to be closed or the coordinate index type to be finite.

Source: project-04, P.M95177, lines 8–30, declaration `gen`.
The exact archive link is in the README. This teaching proof only
imports Mathlib; the reversible theorem is used only for comparison.
-/

set_option autoImplicit false

namespace GenericTupleTeaching

open MvPolynomial

/-- Only relations that vanish on the whole family enter the ideal. -/
private def vanishingIdeal {k ι : Type} [Field k] (Z : Set (ι → k)) :
    Ideal (MvPolynomial ι k) where
  carrier := {P | ∀ x ∈ Z, eval x P = 0}
  add_mem' := fun {P Q} pVanishes qVanishes x xInZ => by
    rw [map_add, pVanishes x xInZ, qVanishes x xInZ, add_zero]
  zero_mem' := fun x _ => map_zero _
  smul_mem' := fun Q P pVanishes x xInZ => by
    rw [smul_eq_mul, map_mul, pVanishes x xInZ, mul_zero]

-- Project 04 · P.M95177 · lines 11–21 · adapted
private theorem vanishingIdealIsPrime {k ι : Type} [Field k] (Z : Set (ι → k))
    (nonempty : Z.Nonempty)
    (factorTest : ∀ P Q : MvPolynomial ι k,
      (∀ x ∈ Z, eval x (P * Q) = 0) →
      (∀ x ∈ Z, eval x P = 0) ∨ ∀ x ∈ Z, eval x Q = 0) :
    (vanishingIdeal Z).IsPrime := by
  refine ⟨?_, ?_⟩
  · -- Properness uses a single point where 1 evaluates to 1.
    intro wholeRing
    obtain ⟨x, xInZ⟩ := nonempty
    have oneVanishes : (1 : MvPolynomial ι k) ∈ vanishingIdeal Z :=
      wholeRing ▸ Submodule.mem_top
    have impossible : eval x (1 : MvPolynomial ι k) = 0 := oneVanishes x xInZ
    rw [map_one] at impossible
    exact one_ne_zero impossible
  · -- The uniform factor test is precisely the prime-ideal condition.
    intro P Q productVanishes
    exact factorTest P Q productVanishes

-- Project 04 · P.M95177 · lines 8–30 · adapted
/-- There are neither fewer nor more polynomial equations at the tuple
than there are on the entire family. -/
theorem existsTupleWithExactRelations {k ι : Type} [Field k] (Z : Set (ι → k))
    (nonempty : Z.Nonempty)
    (factorTest : ∀ P Q : MvPolynomial ι k,
      (∀ x ∈ Z, eval x (P * Q) = 0) →
      (∀ x ∈ Z, eval x P = 0) ∨ ∀ x ∈ Z, eval x Q = 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ι → L),
      ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ Z, eval x P = 0 := by
  let I := vanishingIdeal Z
  letI : I.IsPrime := vanishingIdealIsPrime Z nonempty factorTest
  let coordinates (i : ι) : I.ResidueField :=
    algebraMap (MvPolynomial ι k) I.ResidueField (X i)
  have evaluateByResidueMap :
      aeval coordinates = IsScalarTower.toAlgHom k (MvPolynomial ι k) I.ResidueField := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  refine ⟨I.ResidueField, inferInstance, inferInstance, coordinates, fun P => ?_⟩
  rw [evaluateByResidueMap]
  change algebraMap (MvPolynomial ι k) I.ResidueField P = 0 ↔ P ∈ I
  exact Ideal.algebraMap_residueField_eq_zero

end GenericTupleTeaching
