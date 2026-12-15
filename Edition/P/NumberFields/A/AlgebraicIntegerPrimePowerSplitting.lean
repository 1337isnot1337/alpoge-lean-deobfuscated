/- Reading edition
Uses principality of class number powers to split a positive power of a nonzero algebraic
integer into factors dividing a prime power and an integer coprime to that prime.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

namespace ArithmeticCore.NumberFields
open NumberField

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem ideal_pow_classNumber_is_principal {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    (I ^ classNumber 𝔽).IsPrincipal := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 𝔽)) := mem_nonZeroDivisors_of_ne_zero hI
  have hIdealClassPowEq : (⟨I ^ classNumber 𝔽, pow_mem hI' _⟩ : nonZeroDivisors (Ideal (𝓞 𝔽))) =
      ⟨I, hI'⟩ ^ classNumber 𝔽 := rfl
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _), hIdealClassPowEq, map_pow]
  exact pow_card_eq_one

theorem exists_pow_factorization_at_prime (ℓ : ℕ) (hℓ : ℓ.Prime) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    ∃ (h M : ℕ) (α β : 𝓞 𝔽) (m : ℤ), 0 < h ∧ a ^ h = α * β ∧ α ∣ (ℓ : 𝓞 𝔽) ^ M ∧ m ≠ 0 ∧
      ¬ (ℓ : ℤ) ∣ m ∧ β ∣ (m : 𝓞 𝔽) := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨k, m, hm, hNotDvd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [hNotDvd, mul_zero])
  have hcop : IsCoprime ((ℓ ^ k : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (((hℓ.coprime_iff_not_dvd).mpr hm).pow_left k)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 𝔽) * (ℓ : 𝓞 𝔽) ^ k + (v : 𝓞 𝔽) * (m : 𝓞 𝔽) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 𝔽) huv
    push_cast at this
    exact this
  have hmem : ((ℓ : 𝓞 𝔽) ^ k * (m : 𝓞 𝔽)) ∈ Ideal.span {a} := by
    have := Ideal.absNorm_mem (Ideal.span {a})
    rw [hNotDvd] at this
    push_cast at this
    exact this
  set A : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(ℓ : 𝓞 𝔽) ^ k} with hA
  set B : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(m : 𝓞 𝔽)} with hB
  have hAB : A * B = Ideal.span {a} := by
    apply le_antisymm
    · rw [hA, hB, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (ℓ : 𝓞 𝔽) ^ k * a ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h2 : a * (m : 𝓞 𝔽) ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have h3 : a = (u : 𝓞 𝔽) * ((ℓ : 𝓞 𝔽) ^ k * a) + (v : 𝓞 𝔽) * (a * (m : 𝓞 𝔽)) := by
        linear_combination (-a) * huv'
      rw [h3]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hANeBot : A ≠ ⊥ := by
    intro h0
    have : a ∈ A := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  have hBNeBot : B ≠ ⊥ := by
    intro h0
    have : a ∈ B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  set h := classNumber 𝔽
  have := ideal_pow_classNumber_is_principal hANeBot
  have := ideal_pow_classNumber_is_principal hBNeBot
  set α := Submodule.IsPrincipal.generator (A ^ h)
  set β' := Submodule.IsPrincipal.generator (B ^ h)
  have hα : Ideal.span {α} = A ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hβ' : Ideal.span {β'} = B ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hSpanEq : Ideal.span {α * β'} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hα, hβ', ← mul_pow, hAB,
      Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hSpanEq
  refine ⟨h, k * h, α, β' * w, ((m ^ h : ℕ) : ℤ), classNumber_pos 𝔽, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, mul_assoc]
  · rw [← Ideal.mem_span_singleton, hα, pow_mul]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
  · exact_mod_cast pow_ne_zero h hm0
  · rw [Int.natCast_dvd_natCast]
    exact fun hd => hm (hℓ.dvd_of_dvd_pow hd)
  · rw [Units.mul_right_dvd, ← Ideal.mem_span_singleton, hβ']
    push_cast
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h

end ArithmeticCore.NumberFields
