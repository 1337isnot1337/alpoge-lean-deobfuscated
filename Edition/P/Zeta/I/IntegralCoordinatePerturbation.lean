/- Reading edition
Shows that perturbing each supported prime coordinate by at most η preserves integral
coordinate closeness whenever the new tolerance covers δ + η.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.CoordinatePerturbation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_coordinates_close_of_dist_le {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {ω : PrimeWeights2} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : HasWeightedReductionApproximation w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : HasWeightedReductionApproximation w ω y x' e ε := by
  obtain ⟨g, hg0, hGCondition, hm⟩ := hc
  refine ⟨g, hg0, hGCondition, PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.reduce2 P y) (x P) (x' P)
  linarith [hx P hP]

end ZetaTheory.GridApproximation.CoordinatePerturbation
