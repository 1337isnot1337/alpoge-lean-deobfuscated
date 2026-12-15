/- Reading edition
Defines the j-th digit layer of a mod pᵏ variable, a tilted row weight (r − i)ω + c, and
the box sum of weighted supports along a projective point.
-/

module
public import P.Zeta.L.LevelOneInterpolationEnergy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.EnergyBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def digitLayer {r n : ℕ} (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : SampleDomain → Fin (r + 1) → ZMod p :=
  fun ω α => slotCompression p j (Z ω α)

def tiltedWeight2 (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def layerSupportSum (D : WeightedSupportSystem W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : SampleDomain → Fin (r + 1) → ZMod p) : IntegralProjectivePoint → W.M.F
  | none => coneSum Finset.univ fun i => D.digitPartition (ZeroEstimates.cut2 p (γ (Fin.rev i))) fun ω => e ω i
  | some u => coneSum Finset.univ fun i => D.digitPartition (ZeroEstimates.cut2 p (γ i)) fun ω => binomialMatrix (u : ZMod p) (e ω) i

end ZetaTheory.ProjectiveLineShells.EnergyBounds
