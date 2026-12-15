/- Reading edition
Shows that a quantitative profile estimate remains valid when both its size bound and its
error allowance are increased.
-/

module
public import P.ZeroEstimates.F.FieldRegimeSizeBounds
public import P.ZeroEstimates.D.DepthOnePlateauApproximation
public import P.ZeroEstimates.W.WeightedApproximationTransport
public import P.ZeroEstimates.W.WeightedProfileSumBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace RectangleLemmas
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem has_of_le_bounds2 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end RectangleLemmas
end ZeroEstimates.Field.Quantitative2
