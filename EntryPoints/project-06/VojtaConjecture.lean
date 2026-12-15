import Statements.VojtaConjectureDefinitions
import P.Arithmetic.E.EffectiveHeightInequalityAssembly

/-!
The proof pairs the explicit Vojta inequality with the result covering both bounded and
unrestricted extension degrees. The reverse direction of an imported equivalence
converts this conjunction into the public statement.

Source · project-06 · Statements.VojtaConjectureProved · lines 1–5
-/

namespace ReadingEdition.VojtaConjectureAdapter

open VojtaStatementTransport renaming
  iff → vojtaConjectureStatementIff
open ArithmeticCore.VarietyHeights (importedVojtaExplicitProof importedVojtaBothDegreesProof)

theorem VojtaConjectureProof.proveVojtaConjecture : VojtaConjecture.Statement :=
  -- The equivalence requires the explicit inequality first and the two degree regimes
  -- together as the second conjunct.
  vojtaConjectureStatementIff.mpr ⟨importedVojtaExplicitProof, importedVojtaBothDegreesProof⟩

end ReadingEdition.VojtaConjectureAdapter
