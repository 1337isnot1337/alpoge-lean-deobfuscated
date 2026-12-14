import Statements.SerreUniformityQuestion
import P.M38520

/-!
For a non-CM elliptic curve over a number field, the proof extracts the first conjunct
of an imported result to obtain containment of the special linear group and full image
at primes unramified in the field. It specializes the coefficient of the fourth power of
the field degree to 2 ^ 2 ^ 2 ^ 20.

Source · project-06 · Statements.SerreUniformityQuestionProvedWA · lines 1–22
-/

namespace ReadingEdition.SerreUniformityQuestionWAAdapter

open w908563 renaming
  v819083 → importedPoints,
  v089970 → importedArithmeticAction,
  w192991 → importedWithoutComplexMultiplication,
  w524132 → importedContainsSpecialLinear,
  v359527 → importedFullImage,
  v419420 → importedStrengthenedLargeImageAbove
open w461327 renaming
  v656763 → importedStrengthenedLargeImageExplicitBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

-- The public and imported predicates describe the same torsion points, Galois action
-- and image conditions.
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
