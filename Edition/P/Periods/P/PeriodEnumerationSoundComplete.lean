/- Reading edition
Proves the bounded period encoding enumeration is sound and, under a coordinate
boundedness hypothesis, complete for abelian varieties with good reduction, then derives
the general enumeration correctness statement.
-/

import P.Periods.E.ExplicitPeriodEnumerationCorrectness
import P.Periods.P.PartialPeriodEnumerationCorrectness
import P.Periods.S.SplitPresentationAtCodeSize

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois Witnesses

theorem bounded_enumeration_sound_complete {n : ℕ} {K : ComplexSubfield} [NumberField K] {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (basisCombination2 β δ)) (E b : ℕ) :
    (∀ x ∈ encodingsOfHeightBound T E δ b, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A) ∧
      (Bounded2 (b + n) (arithmeticModulusBound T δ b) (searchBound (b + n) (arithmeticModulusBound T δ b) E) →
        ∀ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ encodingsOfHeightBound T E δ b, QuotientRepresentation (x.realize2 β) A) := by
  unfold encodingsOfHeightBound
  generalize searchBound (b + n) (arithmeticModulusBound T δ b) E = S
  exact (bounded_encodings_sound_and_complete table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ S) (inertia_fixes_above_modulus table)
    (fun p _ ι l => (norm_delta_and_double_eq_one table δ₀ int p ι l).2) b (hasSplitPresentation_codeSize table _)).imp
      (sound_of_output_certificates int (nine_dvd_adjusted_factorial _ S)) fun q bound => complete_of_small_certificates table δ₀ int bound rfl rfl q

theorem period_enumeration_correct : PeriodEnumerationCorrect := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (bounded_enumeration_sound_complete table δ₀ int _ b).imp_right fun q => q (uniform_bounds_of_weighted_tangent e C h _ _ _ le_rfl)

end PeriodLatticeRealization.PeriodEncodingEnumeration
