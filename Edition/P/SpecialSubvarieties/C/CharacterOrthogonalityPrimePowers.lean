/- Reading edition
Evaluates the sum over all Dirichlet characters modulo N at pᵏ as φ(N) when p does not
divide N and its order divides k, and zero otherwise.
-/

import Mathlib

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem sum_chars_prime_pow_eq_ite {N : ℕ} [NeZero N] {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ χ : DirichletCharacter ℂ N, χ ((p ^ k : ℕ) : ZMod N) =
      if ¬ p ∣ N ∧ orderOf (p : ZMod N) ∣ k then (N.totient : ℂ) else 0 := by
  rw [Nat.cast_pow, DirichletCharacter.sum_characters_eq]
  by_cases hNotDvd : p ∣ N
  · have hPowNeOne : ¬ ((p : ZMod N) ^ k = 1) := by
      intro h
      have hu : IsUnit (p : ZMod N) := IsUnit.of_pow_eq_one h (by omega)
      rw [ZMod.isUnit_iff_coprime] at hu
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hu hNotDvd
    simp [hPowNeOne, hNotDvd]
  · have hiff : (p : ZMod N) ^ k = 1 ↔ orderOf (p : ZMod N) ∣ k := orderOf_dvd_iff_pow_eq_one.symm
    by_cases h : orderOf (p : ZMod N) ∣ k
    · simp [hiff.2 h, hNotDvd, h]
    · have h' : ¬ ((p : ZMod N) ^ k = 1) := fun e => h (hiff.1 e)
      simp [h', hNotDvd, h]

end PairBounds2

end Deduction2
