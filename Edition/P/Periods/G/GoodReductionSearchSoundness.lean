/- Reading edition
Establishes that each returned polynomial encoding represents an abelian variety
satisfying the specified dimension and good reduction conditions.
-/

import P.Periods.P.PeriodEnumerationSoundCompleteVariant

open ArithBounds.IsArithmeticSubgroup
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

def PeriodSearchSoundness : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : AlgebraicIntermediateField2) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodingCode β δ) →
      ∀ x ∈ periodEncodings T e C δ b, ∃ A : AbelianVariety5 K, GoodReductionAwayFrom b (encodingCode β δ) A ∧
        QuotientRepresentation (x.joinAt β) A

theorem period_search_soundness : PeriodSearchSoundness :=
  fun _ _ _ _ _ _ _ table _ b δ₀ int => (bounded_enumeration_sound_complete table δ₀ int _ b).1

end PeriodLatticeRealization.PeriodEncodingEnumeration
