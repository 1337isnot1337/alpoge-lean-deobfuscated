/- Reading edition
Let d be the degree of the number field. For a non-CM elliptic curve and a prime p above
(2 ^ 2 ^ 2 ^ 20) · d^4, the image contains SL₂. If p does not divide the field
discriminant, the image is all of GL₂. Both conclusions come from the first conjunct of
the imported theorem.
-/

import Statements.SerreUniformityQuestion
import P.AdditionalResults.E.ExplicitUniformGaloisImageBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreLargeImageProof.definitions_eq :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.GaloisImages2.AlgClosurePoints ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.GaloisImages2.act2 ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.GaloisImages2.WithoutComplexMultiplication2 ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.GaloisImages2.ContainsSpecialLinear2 ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.GaloisImages2.Full2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SerreLargeImageProof.target_matches (c : ℕ) (h : _root_.GaloisImages2.Uniform3 c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem SerreLargeImageProof.cut (c : ℕ) (h : _root_.GaloisImages2.Uniform3 c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem SerreLargeImageProof.published_result : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := SerreLargeImageProof.cut _ LargeGaloisImages.importedStrengthenedLargeImageExplicitBound
