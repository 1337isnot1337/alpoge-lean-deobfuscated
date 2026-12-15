/- Reading edition
The proof applies the established equivalence between the public height conjecture and
five imported assertions. It combines the two Ackermann height bounds with stability of
the degree, sharpness of the slope and the occurrence of all abelian varieties in
families.
-/

import Statements.HeightConjectureDefinitions
import P.AbelianHeights.A.AbelianHeightConjectureAssembly
import P.Arithmetic.A.AckermannPointsAndHeightBoundsPart2

theorem HeightConjectureProof.published_result : HeightConjecture.Statement := HeightConjectureEquiv.iff.2
  ⟨_root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.importedStableHeightBound, _root_.ArithmeticCore.Effective.DualAssembly.importedStableNeronHeightBound,
    _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.importedDegreeStability, _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.importedSlopeSharpness,
    _root_.ArithmeticCore.Effective.DualAssembly.importedAllVarietiesOccurInFamilies⟩
