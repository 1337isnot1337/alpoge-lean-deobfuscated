import Statements.VojtaConjectureDefinitions
import P.M11458

/-!
The proof pairs the explicit Vojta inequality with the result covering both bounded and
unrestricted extension degrees. The reverse direction of an imported equivalence
converts this conjunction into the public statement.

Source · project-06 · Statements.VojtaConjectureProved · lines 1–5
-/

namespace ReadingEdition.VojtaConjectureAdapter

open w873921 renaming
  iff → vojtaConjectureStatementIff
open w439130.w197636 renaming
  w681323 → importedVojtaExplicitProof,
  w334699 → importedVojtaBothDegreesProof

theorem VojtaConjectureProof.proveVojtaConjecture : VojtaConjecture.Statement :=
  -- The equivalence requires the explicit inequality first and the two degree regimes
  -- together as the second conjunct.
  vojtaConjectureStatementIff.mpr ⟨importedVojtaExplicitProof, importedVojtaBothDegreesProof⟩

end ReadingEdition.VojtaConjectureAdapter
