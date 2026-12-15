/- Reading edition
Defines standard digit coordinates from basis vectors under an embedding, and the model
point formed by a ramp table point plus half r times the tail part.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D)

def digitIndex (ι : ℕ ↪ ℕ) (r : ℕ) : SampleDomain → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => coordForm ι (basisVector (l : ℕ) : LevelVector p 0) ω

def point2 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : IntegralProjectivePoint) : W.M.F :=
  nodeShellPoint S 1 (descendingProfileFamily r 1 (indicatorWeight U)) (digitIndex ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.tailPart (indicatorWeight U) lam ι 0 (r + 1)

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
