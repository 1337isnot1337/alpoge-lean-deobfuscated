/- Reading edition
Shows the Hecke realization of an abelian Galois character equals the character at
Frobenius for unramified primes, primes dividing its modulus ramify, and its values have
exponent n.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.G.GaloisCharacterRealization

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma exists_maximal_over2 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, hQMaximal2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, hQMaximal2, hQ.over.symm⟩

private lemma realization_eq_frobenius_value (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (exists_character_of_extension K L χ).choose_spec.1 Q σ hσ
  change (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem realization_eq_at_unramified (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hUnramified2 : ¬ RayNormReciprocity.isRamifiedPrime K L p) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun p = (χ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) : ℂ) := by
  obtain ⟨Q, hQMaximal2, hQ⟩ := exists_maximal_over2 (L := L) p hp
  have := hQMaximal2
  have hQProp := RayNormReciprocity.inertia_eq_bot_of_unramified hUnramified2 Q hQ
  have hfr := RayNormReciprocity.isArithFrob_frobenius hab hp hUnramified2 Q hQ
  have h := realization_eq_frobenius_value χ Q _ hfr (Or.inr hQProp)
  rw [hQ] at h
  exact h

theorem isRamified_of_modulus_le (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus ≤ p) : RayNormReciprocity.isRamifiedPrime K L p := by
  by_contra hUnramified2
  have hpNeBot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := realization_eq_at_unramified hab χ p hp hUnramified2
  have h0 : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus := by
    by_contra h
    exact h0 (((Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).eq_zero_iff p hpNeBot).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem realization_pow_eq_one {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun I ^ n = 1 := by
  set c := Chebotarev.realizingHeckeCharacter (K := K) (L := L) exists_character_of_extension χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, hQMaximal2, hQ⟩ := exists_maximal_over2 (L := L) p hp
    have := hQMaximal2
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := realization_eq_frobenius_value χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have hCoprimeMod : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpMax : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p hpMax hcp, ih ha hCoprimeMod, one_mul]

end

end Deduction2.ZetaDivisibility.CoverStatement
