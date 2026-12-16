/- Reading edition
Defines a primewise approximation predicate and three level profiles on a grid of cells.
The predicate asks that for most good primes, every uniform digit array close to a given
array gives a shifted value close to the restricted value. One profile is a plain indicator
of levels below a cell height, one is a ramp weighted by r, l and j, and one decays linearly
over a chosen cell set.
-/

module
public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def HasPrimewiseApproximation (sc : InfiniteDepthScaling) (τ' : ℝ) (y : StructuralData w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → sc.ω.ForMostGoodPrimes e fun P =>
    ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      (∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.restrictValue P (y.Y X)) ((w.core P).shiftIncrement (yp P E)) ≤ e

def bandIndicatorProfile2 (g : ExtendedGridPoint) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.schemeTensor i).indicator 1 μ else 0

def shiftedRampProfile (g : ExtendedGridPoint) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.schemeTensor i).indicator 1 μ
    else 0

def linearDecayProfile (g : ExtendedGridPoint) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.schemeTensor i).indicator 1 μ

end ZetaTheory.Full2
