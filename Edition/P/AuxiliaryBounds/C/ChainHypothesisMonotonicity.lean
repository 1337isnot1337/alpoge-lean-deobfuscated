/- Reading edition
Proves that the quantitative hypothesis remains true after enlarging the height bound and
the error parameter, in the imported chain namespace.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.D.DilatedProfilesAndShaving

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem has_mono2 (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hf, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, hf, hsum.trans he, hP⟩

end ImportedChain
end ZeroEstimates.Field.Quantitative2
