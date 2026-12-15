/- Reading edition
Applies the reciprocity construction to the analytic continuation result for Hecke
characters to obtain characters realizing the prescribed Frobenius and real-place data.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.G.GaloisCharacterRealizationFromAnalysis
import P.Analytic.H.HeckeContinuationAndGrowthAssembly

namespace Deduction2

theorem exists_character_of_extension : galoisCharacterRealization :=
  RayNormReciprocity.character_realization_of_hecke character_result

end Deduction2
