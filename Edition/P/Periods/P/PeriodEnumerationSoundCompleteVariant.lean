/- Reading edition
Proves the period encoding enumeration is sound and complete for abelian varieties with
good reduction away from δ, assuming bounded coordinates, and deduces general correctness.
-/

import P.Periods.L.LocalCriteriaForPeriodEnumeration
import P.Periods.E.EncodingCertificateSoundnessVariant
import P.Periods.S.SplitPresentationCodeSizeVariant
import P.Periods.P.PeriodEnumerationCorrectnessDef

open ArithBounds.IsArithmeticSubgroup
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AckermannUniformBounds

theorem bounded_enumeration_sound_complete {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodingCode β δ)) (E b : ℕ) :
    (∀ x ∈ encodingsOfHeightBound T E δ b, ∃ A : AbelianVariety5 K, GoodReductionAwayFrom b (encodingCode β δ) A ∧
      QuotientRepresentation (x.joinAt β) A) ∧
      (Bounded2 (b + n) (arithmeticModulusBound T δ b) (heightSupportEncodingBound (b + n) (arithmeticModulusBound T δ b) E) →
        ∀ A : AbelianVariety5 K, GoodReductionAwayFrom b (encodingCode β δ) A → ∃ x ∈ encodingsOfHeightBound T E δ b,
          QuotientRepresentation (x.joinAt β) A) := by
  unfold encodingsOfHeightBound
  generalize heightSupportEncodingBound (b + n) (arithmeticModulusBound T δ b) E = S
  exact (bounded_encodings_sound_and_complete table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ S)
    (inertia_fixes_above_modulus table)
    (fun p _ ι l => (norm_delta_and_double_eq_one table δ₀ int p ι l).2) b (hasSplitPresentation_codeSize table _)).imp
      (sound_of_output_certificates int (nine_dvd_adjusted_factorial _ S)) fun q bound =>
        complete_of_small_certificates table δ₀ int bound rfl rfl q

theorem period_enumeration_correct : PeriodEnumerationCorrect := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (bounded_enumeration_sound_complete table δ₀ int _ b).imp_right fun q => q (uniform_bounds_of_weighted_tangent e C h _ _ _ le_rfl)

end PeriodLatticeRealization.PeriodEncodingEnumeration
