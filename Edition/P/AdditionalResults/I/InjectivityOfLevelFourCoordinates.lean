/- Reading edition
Proves that two characteristics whose classes differ by N-torsion, with N invertible, and
whose level-four coordinate vectors are proportional must have equal classes modulo the
integer lattice.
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
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.T.ThetaCoordinateTorsionInjectivity
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic Torsion5.TwistedTheta Polynomial
noncomputable section
namespace diagonalEqualizer.K.Injectivity

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : RatCharSpace (Fin g) → k}
  {φ : AddMonoid.End (RatCharSpace (Fin g) ⧸ intLattice (Fin g))} (h : RiemannThetaRelations E θ) (t : (2 : k) ≠ 0) (s : NonvanishingOnTorsionCosets 2 θ) (r : HasPrimitiveRootValues E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : RatCharSpace (Fin g)} (o : N • ((b : RatCharSpace (Fin g) ⧸ intLattice (Fin g)) - b') = 0) {c : k}
    (e : levelThetaCoord 4 E θ b = c • levelThetaCoord 4 E θ b') : (b : RatCharSpace (Fin g) ⧸ intLattice (Fin g)) = b' := by
  obtain ⟨d, e⟩ := ThetaArithmetic.T.ThetaInjectivity.exists_proportional_translate (ThetaArithmetic.T.level_square_coords_addition_law h.thetaRel le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (ThetaArithmetic.T.mem_lattice_of_proportional_coords h.thetaRel Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end diagonalEqualizer.K.Injectivity

end
