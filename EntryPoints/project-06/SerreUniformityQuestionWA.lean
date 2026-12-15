import Statements.SerreUniformityQuestion
import P.AdditionalResults.E.ExplicitUniformGaloisImageBound

/-!
Let d be the degree of the number field. For a non-CM elliptic curve and a
prime p above (2 ^ 2 ^ 2 ^ 20) · d^4, the image contains SL₂. If p does not
divide the field discriminant, the image is all of GL₂. Both conclusions
come from the first conjunct of the imported theorem.

Source · project-06 · Statements.SerreUniformityQuestionProvedWA · lines 1–22
-/

namespace ReadingEdition.SerreUniformityQuestionWAAdapter

open GaloisImages2 renaming
  AlgClosurePoints → importedPoints,
  act2 → importedArithmeticAction,
  WithoutComplexMultiplication2 → importedWithoutComplexMultiplication,
  ContainsSpecialLinear2 → importedContainsSpecialLinear,
  Full2 → importedFullImage,
  Uniform3 → importedStrengthenedLargeImageAbove
open LargeGaloisImages (importedStrengthenedLargeImageExplicitBound)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- The predicates agree on the full point group over the algebraic closure,
-- the Galois action and the image conditions.
theorem SerreLargeImageProof.galoisImageDefinitions_eq_imported :
    @SerreUniformityQuestion.GaloisImages.Points = @importedPoints ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @importedArithmeticAction ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @importedWithoutComplexMultiplication ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @importedContainsSpecialLinear ∧
    @SerreUniformityQuestion.GaloisImages.Full = @importedFullImage :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- The first conjunct after fixing the field, curve and prime has exactly the public
-- large image proposition as its quantified type.
theorem SerreLargeImageProof.largeImageAbove_eq_firstConjunct (c : ℕ) (h : importedStrengthenedLargeImageAbove c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

-- Project the required implication for each prime while retaining the arbitrary
-- threshold coefficient.
theorem SerreLargeImageProof.cut (c : ℕ) (h : importedStrengthenedLargeImageAbove c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

-- Apply the projection to the imported theorem at the explicit coefficient required by
-- the public statement.
theorem SerreLargeImageProof.serreLargeImageAboveExplicitBound : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := SerreLargeImageProof.cut _ importedStrengthenedLargeImageExplicitBound

end ReadingEdition.SerreUniformityQuestionWAAdapter
