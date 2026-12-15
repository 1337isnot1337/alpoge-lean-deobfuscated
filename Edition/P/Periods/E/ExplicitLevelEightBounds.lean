/- Reading edition
Defines explicit natural-number bounds built from factorials and powers of dimension and
level, including a factorial of a degree bound for level-eight theta systems.
-/

import P.Periods.B.BihomogeneousThetaSystemConstruction

namespace PeriodLatticeRealization

open HeightConstants

def thetaLevelBound (g : ℕ) : ℕ := 4 * reductionConstant g

def thetaSystemBound (g M : ℕ) : ℕ := combinedSystemBound (combinedDimensionLevelBound g M) 8 (4 * (g + 1)) (4 ^ g)

def levelEightDegreeBound (g M : ℕ) : ℕ := dependenceHeightBound (thetaSystemBound g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (algebraic_dependence_degree (thetaSystemBound g M) * (4 * M ^ 2) * 4 ^ g)

def separationFactorialBound (g M : ℕ) : ℕ := (levelEightDegreeBound g M).factorial

end PeriodLatticeRealization
