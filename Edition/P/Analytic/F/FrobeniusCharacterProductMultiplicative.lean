/- Reading edition
Shows the ideal function given by multiplying a Galois character over Frobenius elements
of prime factors equals one on the unit ideal, is multiplicative, matches Frobenius on
primes, and has norm one.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem frobeniusCharProd_top (ψ : Gal(M/K) →* ℂˣ) : frobeniusCharacterProduct K M ψ ⊤ = 1 := by
  unfold frobeniusCharacterProduct
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem frobeniusCharProd_mul (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIndexJ : J ≠ ⊥) :
    frobeniusCharacterProduct K M ψ (I * J) = frobeniusCharacterProduct K M ψ I * frobeniusCharacterProduct K M ψ J := by
  unfold frobeniusCharacterProduct
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using hIndexJ),
    Multiset.map_add, Multiset.prod_add]

theorem frobeniusCharProd_prime (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : frobeniusCharacterProduct K M ψ p = ψ (arithmeticFrobeniusOrOne K M p) := by
  unfold frobeniusCharacterProduct
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem norm_frobeniusCharProd_eq_one (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖frobeniusCharacterProduct K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have hPsiPowCard : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one hPsiPowCard Nat.card_pos.ne'
  unfold frobeniusCharacterProduct
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end RayNormReciprocity

end Deduction2
