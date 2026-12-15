/- Reading edition
Shows the bound predicate on prime-indexed profile families depends only on profiles at
supported primes, is monotone in the bound and error parameters, and transfers along equal
moduli.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.T.TruncatedRampProfileLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

section EncodesPermutation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.Has2.congr_on_primes {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.Has2 ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.Has2 ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, hErrorNonneg19, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem Setup2.Has2.mono {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.Has2 ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hErrorNonneg19, hfe.trans he, hf⟩

theorem Setup2.Has2.of_levels_eq {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.Has2 ω S n a β q B e) (hq : q = q') : w.Has2 ω S n a β q' B e := by
  subst hq
  exact h

end EncodesPermutation

end ZeroEstimates.Field.Quantitative2
