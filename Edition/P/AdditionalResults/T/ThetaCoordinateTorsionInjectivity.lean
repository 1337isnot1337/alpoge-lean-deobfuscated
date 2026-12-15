/- Reading edition
Shows that a torsion point whose level r² theta coordinates are proportional to those at
the origin must lie in the integer lattice, under primality and invertibility assumptions.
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
import P.AdditionalResults.T.ThetaTorsionInjectivityLemmas

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem mem_lattice_of_proportional_coords {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : RatCharSpace (Fin g) → k} (h : AbstractTheta r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : NonvanishingOnTorsionCosets r θ) (he : HasPrimitiveRootValues E) {a : RatCharSpace (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ intLattice _) {c : k}
    (hc : levelThetaCoord (r ^ 2) E θ a = c • levelThetaCoord (r ^ 2) E θ 0) : a ∈ intLattice _ :=
  ThetaInjectivity.inj h hr h₀ hs he hm ha hc

end ThetaArithmetic.T
