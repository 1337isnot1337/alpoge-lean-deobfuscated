/- Reading edition
Shows that every ideal class of a number field has a nonzero integral ideal representative
coprime to any prescribed nonzero ideal.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_coprime_class_representative (𝔪 : Ideal (𝓞 K)) (hIdealNeBot10 : 𝔪 ≠ ⊥) (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) 𝔪 := by
  classical
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective C⁻¹
  have hI0 : (I : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
  by_cases htop : 𝔪 = ⊤
  · obtain ⟨J, hMkJEqC⟩ := ClassGroup.mk0_surjective C
    refine ⟨J, hMkJEqC, ?_⟩
    rw [htop, Ideal.isCoprime_iff_sup_eq]
    exact sup_top_eq _
  have hle : (I : Ideal (𝓞 K)) * 𝔪 ≤ I := by
    simpa [mul_comm] using Ideal.mul_le_left (I := (I : Ideal (𝓞 K))) (J := 𝔪)
  have hIMulMNeZero : (I : Ideal (𝓞 K)) * 𝔪 ≠ 0 := mul_ne_zero hI0 (by simpa using hIdealNeBot10)
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hIMulMNeZero
  have haI : Ideal.span {a} ≤ (I : Ideal (𝓞 K)) := ha ▸ le_sup_right
  obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.mpr haI
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at ha
    apply htop
    have : (I : Ideal (𝓞 K)) * 𝔪 = (I : Ideal (𝓞 K)) * ⊤ := by rw [Ideal.mul_top, ha]
    exact mul_left_cancel₀ hI0 this
  have hJPrimeNeZero : J' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact ha0 hJ'
  refine ⟨⟨J', mem_nonZeroDivisors_of_ne_zero hJPrimeNeZero⟩, ?_, ?_⟩
  · have h1 : ClassGroup.mk0 (⟨J', mem_nonZeroDivisors_of_ne_zero hJPrimeNeZero⟩ : (Ideal (𝓞 K))⁰) =
        (ClassGroup.mk0 I)⁻¹ := by
      rw [ClassGroup.mk0_eq_mk0_inv_iff]
      exact ⟨a, ha0, by rw [hJ', mul_comm]⟩
    rw [h1, hI, inv_inv]
  · rw [Ideal.isCoprime_iff_sup_eq]
    have h2 : (I : Ideal (𝓞 K)) * (𝔪 ⊔ J') = (I : Ideal (𝓞 K)) * ⊤ := by
      rw [Ideal.mul_sup, ← hJ', ha, Ideal.mul_top]
    rw [sup_comm]
    exact mul_left_cancel₀ hI0 h2

end HeckeAnalysis

end Deduction2
