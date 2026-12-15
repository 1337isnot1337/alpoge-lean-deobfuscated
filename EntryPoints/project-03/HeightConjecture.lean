import Statements.HeightConjectureDefinitions
import P.AbelianHeights.A.AbelianHeightConjectureAssembly
import P.Arithmetic.A.AckermannPointsAndHeightBoundsPart2

/-!
The proof applies the established equivalence between the public height conjecture and
five imported assertions. It combines the two Ackermann height bounds with stability of
the degree, sharpness of the slope and the occurrence of all abelian varieties in
families.

Source · project-03 · Statements.HeightConjectureProved · lines 1–8
-/

namespace ReadingEdition.HeightConjectureAdapter

open HeightConjectureEquiv renaming
  iff → heightConjectureStatementIff
open ArithmeticCore.AbelianHeights2.ArtinSchreier (importedStableHeightBound importedDegreeStability)
open ArithmeticCore.AbelianHeights2.ArtinSchreier (importedSlopeSharpness)
open ArithmeticCore.Effective.DualAssembly (importedStableNeronHeightBound importedAllVarietiesOccurInFamilies)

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
