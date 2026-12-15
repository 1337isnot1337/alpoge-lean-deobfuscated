/- Reading edition
Uses surjectivity of Witt vector Frobenius to choose coordinatewise preimages satisfying
the prescribed relation above each Witt vector family.
-/

import P.NumberFields.W.WittComparisonReductionStatementsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
open ArithmeticCore.NumberFields

namespace LiesOverExistence

theorem witt_frobenius_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : ResidueClosureWittVectors p → ResidueClosureWittVectors p) := by
  have h := (WittVector.frobeniusEquiv p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end LiesOverExistence

theorem exists_lies_over : LiesOverExistence := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordIndex dep, ∃ x : ResidueClosureWittVectors p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (LiesOverExistence.witt_frobenius_surjective p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end ArithmeticCore.NumberFields.CMFieldProperties2.ScaledWittComparison
