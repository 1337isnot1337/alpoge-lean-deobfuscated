/- Reading edition
Hecke characters coming from nontrivial ray class quotient characters are nonprincipal,
and summing powers of these characters at a prime gives the quotient size precisely on the
trivial ray norm class.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayClassCharacterHecke

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem rayCharacterToHecke_not_principal (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)] (χ : RayNormQuotient K M m →* ℂˣ)
    (hχ : χ ≠ 1) : ¬ (rayCharacterToHecke hm χ).IsPrincipalCharacter := by
  intro hP
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hχ
  obtain ⟨I, hI, rfl⟩ := exists_rayClassMk_eq x
  have h := hP I hI.1 hI.2
  change idealCharacterOrZero χ I = 1 at h
  rw [idealCharacterOrZero, dif_pos hI] at h
  apply hx
  rw [MonoidHom.one_apply]
  exact Units.val_eq_one.mp h

open scoped Classical in
theorem finsum_rayCharacter_pow_prime (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (hk : 1 ≤ k) :
    ∑ᶠ χ : RayNormQuotient K M m →* ℂˣ, (rayCharacterToHecke hm χ).toFun v.asIdeal ^ k =
      if IsCoprime v.asIdeal m ∧ rayNormRelation K M m (v.asIdeal ^ k) ⊤ then
        (Nat.card (RayNormQuotient K M m) : ℂ) else 0 := by
  have := isCancelMul_rayNormQuotient K M m
  have hMapPow : ∀ (χ : RayNormQuotient K M m →* ℂˣ) (n : ℕ),
      idealCharacterOrZero χ (v.asIdeal ^ n) = idealCharacterOrZero χ v.asIdeal ^ n := by
    intro χ n
    induction n with
    | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, characterArithmetic_top]
    | succ n ih => rw [pow_succ, characterArithmetic_mul, ih, pow_succ]
  by_cases hc : IsCoprime v.asIdeal m
  · have hIdealNeBot : v.asIdeal ≠ ⊥ := v.ne_bot
    have hIdealPowNeBot : v.asIdeal ^ k ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot] at hIdealNeBot ⊢
      exact pow_ne_zero k hIdealNeBot
    have h : v.asIdeal ^ k ≠ ⊥ ∧ IsCoprime (v.asIdeal ^ k) m := ⟨hIdealPowNeBot, hc.pow_left⟩
    have hs : ∀ χ : RayNormQuotient K M m →* ℂˣ,
        (rayCharacterToHecke hm χ).toFun v.asIdeal ^ k = (χ (rayClassMk h) : ℂ) := by
      intro χ
      change idealCharacterOrZero χ v.asIdeal ^ k = _
      rw [← hMapPow, idealCharacterOrZero, dif_pos h]
    rw [finsum_congr hs, sum_characters_eq2]
    have hiff : rayClassMk (M := M) h = 1 ↔ rayNormRelation K M m (v.asIdeal ^ k) ⊤ := by
      rw [← rayClassMk_one (M := M) (m := m), rayClassMk_mul]
    by_cases hr : rayNormRelation K M m (v.asIdeal ^ k) ⊤
    · rw [if_pos (hiff.mpr hr), if_pos ⟨hc, hr⟩]
    · rw [if_neg (fun e => hr (hiff.mp e)), if_neg (fun e => hr e.2)]
  · have h0 : ∀ χ : RayNormQuotient K M m →* ℂˣ, (rayCharacterToHecke hm χ).toFun v.asIdeal ^ k = 0 := by
      intro χ
      change idealCharacterOrZero χ v.asIdeal ^ k = 0
      rw [(characterArithmetic_eq_zero_iff χ _ v.ne_bot).mpr hc, zero_pow (by omega)]
    rw [finsum_congr h0, finsum_zero, if_neg (fun e => hc e.1)]

end ResidueRing

end RayNormReciprocity

end Deduction2
