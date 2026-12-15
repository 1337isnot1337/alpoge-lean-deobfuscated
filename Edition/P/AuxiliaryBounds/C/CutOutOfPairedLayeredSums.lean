/- Reading edition
Shows that cutting out at weight θ a paired sum of layered digit sums equals the paired
layered sum of profiles shifted down by θ, for nondegenerate pairs.
-/

module
public import P.AuxiliaryBounds.C.ConeMomentBounds
public import P.AuxiliaryBounds.T.ThresholdCutOfDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

theorem cut_out_weighted_sum_pair (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (θ : ℝ≥0) {E E' : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E E')) :
    PrimeCoordinates.cut2 W θ (layeredDigitSum S n a E ⊞₂ layeredDigitSum S n c E') =
      layeredDigitSum S n (fun i μ => a i μ - θ) E ⊞₂ layeredDigitSum S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [Threshold.weighted_sum_depth_zero, box_zero]
    exact Threshold.cut_zero2 S θ
  | succ j => exact Threshold.cut_layeredDigitSum_pair S ha hc θ hE

end ZeroEstimates.Cone
