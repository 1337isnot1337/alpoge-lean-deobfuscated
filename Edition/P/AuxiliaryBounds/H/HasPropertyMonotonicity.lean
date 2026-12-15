/- Reading edition
Shows the property is monotone in its bound and error parameters, so enlarging either
preserves it for all nondegenerate inputs.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.W.WeightedThresholdSumBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace WeightedThresholdLeaves
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem has_of_le_bounds2 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end WeightedThresholdLeaves
end ZeroEstimates.Field.Quantitative2
