/- Reading edition
Defines integer lifts of modular grid pairs, associated graded families, indicator-sum
window weight functions over an index band, and a residual shift action on grid pairs.
-/

module

public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2}

abbrev CoordIndex2 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev weightedSimplex {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (CoordIndex2 κ m → ZMod N)

def gridLiftInt {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) : weightedSimplex 𝓔 N → CoordIndex2 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def simplexFamily {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : StructuralData w (weightedSimplex 𝓔 N) :=
  combineNodes ϖ R fun v => filterFamily m v (gridLiftInt 𝓔 N)

def truncatedSimplexFamily {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : StructuralData w (weightedSimplex 𝓔 N) :=
  TransferCertificate.cutOutInWeight (5 * m) (simplexFamily (w := w) 𝓔 N ϖ R)

def windowIndicatorSum (g : ExtendedGridPoint) {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.schemeTensor i).indicator 1 μ else 0

def residualShiftAct {κ m : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {N N₁ : ℕ} (x : weightedSimplex 𝓔 N) (D : CoordIndex2 κ m → ZMod N₁) :
    weightedSimplex 𝓔 N :=
  (x.1, liftAdd x.2 D)

end ZetaTheory.Filter
