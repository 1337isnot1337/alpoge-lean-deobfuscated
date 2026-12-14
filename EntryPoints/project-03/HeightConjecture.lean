import Statements.HeightConjectureDefinitions
import P.M67914
import P.M34430

/-!
The proof applies the established equivalence between the public height conjecture and
five imported assertions. It combines the two Ackermann height bounds with stability of
the degree, sharpness of the slope and the occurrence of all abelian varieties in
families.

Source · project-03 · Statements.HeightConjectureProved · lines 1–8
-/

namespace ReadingEdition.HeightConjectureAdapter

open w031474 renaming
  iff → heightConjectureStatementIff
open w439130.w611278.w732448 renaming
  w235024 → importedStableHeightBound,
  w780226 → importedDegreeStability,
  w244196 → importedSlopeSharpness
open w439130.w276051.w395789 renaming
  w570642 → importedStableNeronHeightBound,
  w627143 → importedAllVarietiesOccurInFamilies

-- The reverse direction of the equivalence reduces the public conjecture to the five
-- imported results.
theorem HeightConjectureProof.heightConjecture : HeightConjecture.Statement := heightConjectureStatementIff.2
  -- The first two proofs supply the stable height and stable Néron height bounds at
  -- Ackermann level 28.
  ⟨importedStableHeightBound, importedStableNeronHeightBound,
    -- The next two proofs establish the degree characterization of stable height and
    -- sharpness of the slope g/2.
    importedDegreeStability, importedSlopeSharpness,
    -- The family occurrence theorem supplies the final conjunct.
    importedAllVarietiesOccurInFamilies⟩

end ReadingEdition.HeightConjectureAdapter
