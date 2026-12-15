/- Reading edition
Defines and proves that every search output encodes an abelian variety of bounded
dimension with good reduction away from the specified element.
-/

import P.Periods.P.PeriodEnumerationSoundComplete

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois

def PeriodSearchSoundness : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : ComplexSubfield) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basisCombination2 β δ) →
      ∀ x ∈ periodEncodings T e C δ b, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A

theorem period_search_soundness : PeriodSearchSoundness := fun _ _ _ _ _ _ _ table _ b δ₀ int => (bounded_enumeration_sound_complete table δ₀ int _ b).1

end PeriodLatticeRealization.PeriodEncodingEnumeration
