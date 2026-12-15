/- Reading edition
Shows that under the framework hypotheses every characteristic has some nonzero level-four
coordinate, using a quarter-period representative and the multiplicative addition formula.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.D.DyadicThetaProportionalityAddition

set_option linter.unusedSectionVars false
open Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic Torsion5.TwistedTheta Polynomial
noncomputable section
namespace diagonalEqualizer.K.Injectivity

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : RatCharSpace n → k}
  {u u' φ : AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {m m' q : ℕ}
variable (h : RiemannThetaRelations E θ) (t : (2 : k) ≠ 0) (s : NonvanishingOnTorsionCosets 2 θ)
include h
include s

theorem exists_levelCoord_ne_zero (a : RatCharSpace n) : ∃ i, levelThetaCoord 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := exists_quarter_period_rep E (four_smul_mem_of_two_smul_mem m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.thetaRel (4 • a)).symm.trans_ne (mul_ne_zero (ne_zero3 h.thetaRel _) o))⟩

include t
end diagonalEqualizer.K.Injectivity

end
