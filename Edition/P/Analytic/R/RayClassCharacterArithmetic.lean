/- Reading edition
Extends a character of the ray norm quotient to ideals by zero on noncoprime ideals and
proves it is multiplicative, bounded by one, and given on principal congruent ideals by
real-place signs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayCharacterRealSignFactorization
import P.Analytic.F.FiniteMonoidCharacterOrthogonality

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def idealCharacterOrZero (χ : RayNormQuotient K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (rayClassMk h) : ℂ) else 0

noncomputable def characterSigns (χ : RayNormQuotient K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (exists_principal_character_signs χ).choose

theorem characterArithmetic_top (χ : RayNormQuotient K M m →* ℂˣ) : idealCharacterOrZero χ ⊤ = 1 := by
  unfold idealCharacterOrZero
  rw [dite_eq_left (top_nonzero_coprime m), rayClassMk_one, map_one, Units.val_one]

theorem characterArithmetic_mul (χ : RayNormQuotient K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    idealCharacterOrZero χ (I * J) = idealCharacterOrZero χ I * idealCharacterOrZero χ J := by
  unfold idealCharacterOrZero
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases hIndexJ : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (coprime_nonzero_mul hI hIndexJ), dite_eq_left hI, dite_eq_left hIndexJ, rayClassMk_eq_of_rel hI hIndexJ, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right hIndexJ, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply hIndexJ
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem norm_characterArithmetic_le_one [Finite (RayNormQuotient K M m)] (χ : RayNormQuotient K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖idealCharacterOrZero χ I‖ ≤ 1 := by
  have := isCancelMul_rayNormQuotient K M m
  unfold idealCharacterOrZero
  split_ifs with h
  · exact (norm_character_eq_one _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem characterArithmetic_eq_zero_iff (χ : RayNormQuotient K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    idealCharacterOrZero χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold idealCharacterOrZero
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem characterArithmetic_span_principal (χ : RayNormQuotient K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    idealCharacterOrZero χ (Ideal.span {a}) = ∏ v ∈ characterSigns χ, complexSign (embedding_of_isReal v.2 (a : K)) := by
  unfold idealCharacterOrZero characterSigns
  rw [dite_eq_left (span_nonzero_coprime_of_sub_one_mem ha h1)]
  exact (exists_principal_character_signs χ).choose_spec a ha h1

end ResidueRing

end RayNormReciprocity

end Deduction2
