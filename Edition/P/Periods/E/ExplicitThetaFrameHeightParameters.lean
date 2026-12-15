/- Reading edition
Defines explicit level thresholds, coordinate weights, logarithmic height comparison
constants and auxiliary numerical bounds in terms of dimension and theta level.
-/

import P.AdditionalResults.B.BihomogeneousFourierSystem
import P.Periods.S.SiegelReductionDefinitions
import P.AdditionalResults.M.MathlibPairedImportEntry

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2 BoundedFourierSystems

def witt_shear_frame_laws (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def thetaFrameLevelThreshold (g : ℕ) : ℕ :=
  reductionConstant g + 2 * (2 * witt_shear_frame_laws g).factorial * ((witt_shear_frame_laws g).factorial * (witt_shear_frame_laws g * 2 ^ witt_shear_frame_laws g))

def transportedCoordGrading (g e : ℕ) : ℕ := thetaFrameLevelThreshold g + 512 * 4 ^ g * e * witt_shear_frame_laws g * g ^ 2 * (g + 1).factorial

def coordWeight3 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * witt_shear_frame_laws g) +
  4 * ((witt_shear_frame_laws g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (witt_shear_frame_laws g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * witt_shear_frame_laws g) * ((witt_shear_frame_laws g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ witt_shear_frame_laws g) ^ 4

def thetaFrameHeightComparison (g M e : ℕ) : ℕ := logHeightComparisonConstant (combinedSystemBound (coordWeight3 g M) (4 * thetaFrameExponent g) 0 (4 ^ g * e))

def thetaLevelCountingBound (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def thetaRelationCountingBound (g M : ℕ) : ℕ :=
  thetaLevelCountingBound g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end PeriodLatticeRealization
