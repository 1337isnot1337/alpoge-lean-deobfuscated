/- Reading edition
Defines a stage pairing value for mixed lifted points, a per-place error budget in
logarithmic and exponential scale terms, and a mixed lift point for weighted families.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def capPairingValue (w : Setup2 L) {sc : InfiniteDepthScaling} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)) (X : ∀ α, SampleDomain → ResidueVector w.D (q α))
    {Θ : κ → Type} (V : ∀ α, SampleDomain → Θ α) (basePoint6 : w.W.M.F) (s : κ → Place2 L → ℝ) (p : Place2 L) : ℝ :=
  (w.stageFactor p).b ((w.combinedConjugateBoxSum J X ⊞₂ basePoint6) ⊞₂ partitionValue w.W (fun o α => V α o))
    ((w.stageFactor p).nu2 (mixRows w.W (fun α o => (p.1.ι (w.galoisIntegerLift 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def capErrorBudget (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → Place2 L → ℝ) (p : Place2 L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def mixedLiftPoint (w : Setup2 L) (p : Place2 L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, SampleDomain → ResidueVector w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  mixRows w.W (fun α o => p.1.ι (w.galoisIntegerLift 1 (Y α) o)) t

end ZeroEstimates.Field.Quantitative2.LowerBound
