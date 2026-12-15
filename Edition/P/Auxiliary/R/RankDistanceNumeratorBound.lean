/- Reading edition
Shows that the numerator sequence of a rank distance satisfying the prescribed bounds is
eventually at most its underlying natural number sequence.
-/

module

public import P.Auxiliary.F.ForwardStepForAllDepths
public import P.Auxiliary.N.NormalizedLogarithmicScaleLimits

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.RankDistanceEstimates
open GrowthScale
variable {R : GrowthScale} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : Place2} {u v w : ℕ → ℕ}

theorem eventually_le_modulus (hWithinBounds3 : 𝔭.withinBounds R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.convolveMatrix i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWithinBounds3.1] with i hu
  cases 𝔭 with
  | fin u => simp [Place2.convolveMatrix, Place2.u]
  | inf u => simpa [Place2.convolveMatrix] using one_le_two.trans hu

variable (W : HeightEstimateModel R a b c)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.RankDistanceEstimates
