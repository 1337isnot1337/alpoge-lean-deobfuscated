/- Reading edition
If a Galois character's Frobenius product on principal ideals congruent to one mod m
matches real place signs, it extends to a Hecke character of modulus m.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem exists_hecke_of_frobenius_sign_condition (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hPrincipalEq : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      frobeniusCharacterProduct K M χ (Ideal.span {a}) =
        ∏ v ∈ complexifiedRealPlaces K M, complexSign (embedding_of_isReal v.2 (a : K))) :
    ∃ c : HeckeCharacter K, c.modulus = m ∧ c.realSignPlaces = complexifiedRealPlaces K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then frobeniusCharacterProduct K M χ I else 0 := by
  classical
  have hNonzero : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → frobeniusCharacterProduct K M χ I ≠ 0 := by
    intro I _ _ h
    have := norm_frobeniusCharProd_eq_one (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then frobeniusCharacterProduct K M χ I else 0
    modulus := m
    realSignPlaces := complexifiedRealPlaces K M
    modulus_ne_bot := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact frobeniusCharProd_top χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases hIndexJ : J = ⊥
    · subst hIndexJ; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact hIndexJ h
    by_cases hICoprime : IsCoprime I m
    · by_cases hJCoprime : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left hICoprime hJCoprime
        simp only [ne_eq, hI, hIndexJ, hIJ, not_false_eq_true, hICoprime, hJCoprime, hc, and_self, ite_true]
        exact frobeniusCharProd_mul χ hI hIndexJ
      · have hc : ¬ IsCoprime (I * J) m := fun h => hJCoprime (IsCoprime.of_mul_left_right h)
        simp [hIndexJ, hJCoprime, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => hICoprime (IsCoprime.of_mul_left_left h)
      simp [hI, hICoprime, hc]
  · intro I
    split_ifs
    · exact (norm_frobeniusCharProd_eq_one χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact hNonzero I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact hPrincipalEq a ha ham

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
