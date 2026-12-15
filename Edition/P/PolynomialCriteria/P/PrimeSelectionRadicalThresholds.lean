/- Reading edition
Defines a minimum size parameter and a logarithmic radical inequality for coprime positive
integers whose sum exceeds a prescribed logarithmic threshold.
-/

import Mathlib
import P.Elimination.W.WittEliminationBoundsAndStatements
import P.CoordinateModels.S.SectorMatrixVanishingOrder
import Q.AdditionalResults.N.NonzeroSolutionByMassComparison
import Q.AdditionalResults.G.GeometricSeriesMassBounds
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions
import P.Arithmetic.W.WittRuleSystemDimensionGains
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def minimumSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def LogRadicalLowerBoundAboveCutoff (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (StatementData.abcRadical (a * b * c))

end ArithmeticCore.AbcCriteria
