/- Reading edition
Shows that cutting a paired layered digit sum at a threshold subtracts that threshold from
both profiles using truncated subtraction.
-/

module
public import P.ZeroEstimates.D.DigitSumApproximationAndEvenMoments
public import P.ZeroEstimates.N.NondegeneratePairCutOutAction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

theorem cut_out_weighted_sum_pair (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (θ : ℝ≥0) {E E' : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E E')) :
    PrimeCoordinates.cut2 W θ (layeredDigitSum S n a E ⊞₂ layeredDigitSum S n c E') =
      layeredDigitSum S n (fun i μ => a i μ - θ) E ⊞₂ layeredDigitSum S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [ConeBounds3.weighted_sum_depth_zero, box_zero]
    exact ConeBounds3.cut_zero2 S θ
  | succ j => exact ConeBounds3.cut_layeredDigitSum_pair S ha hc θ hE

end ZeroEstimates.Cone
