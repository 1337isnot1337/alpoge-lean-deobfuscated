import Statements.FueterPolyaConjecture
import P.Arithmetic.S.ShafarevichPairingConsequences

/-!
The proof checks that the binary polynomial evaluations and the three integer pairing
predicates agree definitionally with their imported counterparts. The imported proofs of
pairing uniqueness, exclusion of exactly ℕ as the image of ℤ² and nonexistence of
an integer pairing then form the required conjunction.

Source · project-07 · Statements.FueterPolyaConjectureProvedA · lines 1–22
-/

namespace ReadingEdition.FueterPolyaConjectureAAdapter

open ArithmeticCore.Deduction2.BinaryValues2 (importedPairingUniquenessTheorem importedNoIntPairingTheorem)
open ArithmeticCore.Deduction2.BinaryValues2 renaming
  BinaryPolynomial2 → ImportedBinaryPolynomial,
  ev → importedBinaryEvaluation,
  val → importedIntegerEvaluation,
  BinaryRangeNeNaturals → importedNotOntoNat,
  PairingUnique2 → importedPairingUnique,
  NoIntPairing2 → importedNoIntPairing,
  binary_range_ne_naturals → importedNotOntoNatTheorem

-- The polynomial type and both evaluation functions agree definitionally, as do the
-- three predicates built from them.
theorem FueterPolyaIntegerProof.binaryPolynomialDefinitionsAgree :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @ImportedBinaryPolynomial ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @importedBinaryEvaluation ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @importedIntegerEvaluation ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @importedNotOntoNat ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @importedPairingUnique ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @importedNoIntPairing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Unfolding IntegerStatement gives exactly the conjunction of the three imported
-- theorem types.
theorem FueterPolyaIntegerProof.integerStatementEqImportedConjunction :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @importedPairingUniquenessTheorem) ∧
      (type_of% @importedNotOntoNatTheorem) ∧
      (type_of% @importedNoIntPairingTheorem)) :=
  rfl

-- The imported proofs are assembled in the order required by the public integer
-- statement.
theorem FueterPolyaIntegerProof.proveFueterPolyaIntegerStatement : FueterPolyaConjecture.IntegerStatement :=
  ⟨@importedPairingUniquenessTheorem,
    @importedNotOntoNatTheorem,
    @importedNoIntPairingTheorem⟩

end ReadingEdition.FueterPolyaConjectureAAdapter
