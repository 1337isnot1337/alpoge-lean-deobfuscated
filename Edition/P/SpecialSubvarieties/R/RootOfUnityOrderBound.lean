/- Reading edition
Proves n ≤ 2φ(n)² for all naturals, with n ≤ φ(n)² for odd n, via prime power estimates
and multiplicativity, bounding root of unity orders by their minimal polynomial degree.
-/

import Mathlib
import P.AdditionalResults.Z.ZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.ZilberPinkReductionInterfaces.RootOfUnityOrderBound

open Nat

theorem le_pred_sq {p : ℕ} (hp : 3 ≤ p) : p ≤ (p - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  have : m + 3 - 1 = m + 2 := by omega
  rw [this]; nlinarith

theorem prime_pow_le_totient_sq {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ 2 * (φ (p ^ k)) ^ 2 ∧ (Odd (p ^ k) → p ^ k ≤ (φ (p ^ k)) ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp j]
  have hp1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    refine ⟨?_, fun h => ?_⟩
    · have : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
      calc 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        _ ≤ 2 * (2 ^ j * 2 ^ j) := by omega
        _ = 2 * (2 ^ j * (2 - 1)) ^ 2 := by ring
    · exfalso
      have he : Even (2 ^ (j + 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      exact (Nat.not_odd_iff_even.mpr he) h
  · have h3 : 3 ≤ p := by
      have := hp.two_le
      rcases hodd with ⟨t, ht⟩
      omega
    have key : p ^ (j + 1) ≤ (p ^ j * (p - 1)) ^ 2 := by
      have hq := le_pred_sq h3
      calc p ^ (j + 1) = p ^ j * p := by ring
        _ ≤ (p ^ j * p ^ j) * (p - 1) ^ 2 := by
          apply Nat.mul_le_mul _ hq
          exact Nat.le_mul_of_pos_right _ (by positivity)
        _ = (p ^ j * (p - 1)) ^ 2 := by ring
    exact ⟨le_trans key (Nat.le_mul_of_pos_left _ (by norm_num)), fun _ => key⟩

theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * (φ n) ^ 2 ∧ (Odd n → n ≤ (φ n) ^ 2) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact prime_pow_le_totient_sq hp hk
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    have hodd : Odd a ∨ Odd b := by
      by_contra hc
      rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hc
      have h21 : 2 ∣ 1 := by
        have := Nat.dvd_gcd (even_iff_two_dvd.mp hc.1) (even_iff_two_dvd.mp hc.2)
        rwa [Nat.Coprime.gcd_eq_one hab] at this
      have := Nat.le_of_dvd one_pos h21
      omega
    refine ⟨?_, fun h => ?_⟩
    · rcases hodd with h | h
      · calc a * b ≤ (φ a) ^ 2 * (2 * (φ b) ^ 2) := Nat.mul_le_mul (iha.2 h) ihb.1
          _ = 2 * (φ a * φ b) ^ 2 := by ring
      · calc a * b ≤ (2 * (φ a) ^ 2) * (φ b) ^ 2 := Nat.mul_le_mul iha.1 (ihb.2 h)
          _ = 2 * (φ a * φ b) ^ 2 := by ring
    · rw [Nat.odd_mul] at h
      calc a * b ≤ (φ a) ^ 2 * (φ b) ^ 2 := Nat.mul_le_mul (iha.2 h.1) (ihb.2 h.2)
        _ = (φ a * φ b) ^ 2 := by ring

end ModularFiniteness.ZilberPinkReductionInterfaces.RootOfUnityOrderBound

namespace ModularFiniteness.ZilberPinkReductionInterfaces

theorem gram_bounds_holds : ModularFiniteness.ZilberPinkReductionInterfaces.GramDeterminantBounds := by
  intro ζ m d hm hζ hMinpolyDegreeLe
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hζ⟩
  have hn : 0 < orderOf ζ := hfin.orderOf_pos
  have hprim : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hCyclotomicEqMinpoly := Polynomial.cyclotomic_eq_minpoly_rat hprim hn
  have hTotientOrderLe : Nat.totient (orderOf ζ) ≤ d := by
    rw [← Polynomial.natDegree_cyclotomic (orderOf ζ) ℚ, hCyclotomicEqMinpoly]; exact hMinpolyDegreeLe
  calc orderOf ζ ≤ 2 * (Nat.totient (orderOf ζ)) ^ 2 := (RootOfUnityOrderBound.le_two_totient_sq _).1
    _ ≤ 2 * d ^ 2 := by gcongr

end ModularFiniteness.ZilberPinkReductionInterfaces
