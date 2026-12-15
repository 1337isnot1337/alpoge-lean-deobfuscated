/- Reading edition
Defines when a graded family over product residues is dominated by every stacked
approximant at larger moduli in a logarithmic window, up to error δ times the square root
of coordinate count.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

def UniformStackApproximation (sc : InfiniteDepthScaling) {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℕ → ℝ → ℝ≥0) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (y : StructuralData w (∀ α, ZMod (q α))) (lo U δ : ℝ) : Prop :=
  ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
    ∀ J : ∀ α, w.VanishingWeights sc (Q α) (p α),
      Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) y (δ * Real.sqrt (Fintype.card σ))

end ZetaTheory.PrimePowerApproximation
