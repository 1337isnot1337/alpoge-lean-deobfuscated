/- Reading edition
Shows iterated Verschiebung V kills Witt coefficients below the iterate count, and
in characteristic p that (V x)^n vanishes under n-truncation and integers congruent
mod p^n truncate equally. Gives a binomial inverse of (1 + m)^k when m^n = 0.
-/

import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace ArithBounds

section PrimeRing
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem coeff_iterate_verschiebung_eq_zero (x : WittVector p R) {i j : ℕ} (h : j < i) :
    ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0 := by
  induction i generalizing j with
  | zero => exact absurd h j.not_lt_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ j => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem verschiebung_pow_eq_iterate [CharP R p] (x : WittVector p R) (m : ℕ) :
    ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
    rw [pow_succ, hy]
    simpa using WittVector.iterate_verschiebung_mul y x m 1

theorem truncate_verschiebung_pow [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := verschiebung_pow_eq_iterate x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, coeff_iterate_verschiebung_eq_zero y i.2]
  simp

theorem truncate_intCast_of_modEq [CharP R p] (n : ℕ) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (a : WittVector p R) = WittVector.truncate n (b : WittVector p R) := by
  obtain ⟨d, hd⟩ := h.dvd
  have hp : WittVector.truncate n ((p : WittVector p R) ^ n) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R i.2.ne]
      simp
  rw [← sub_add_cancel b a, hd]
  push_cast
  rw [map_add, map_mul, hp, zero_mul, zero_add]

end PrimeRing

theorem one_add_nilpotent_inv_sum {A : Type*} [CommRing A] {m : A} {n : ℕ} (hm : m ^ n = 0)
    (k : ℕ) :
    (1 + m) ^ k *
      ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) * m ^ i = 1 := by
  obtain _ | n := n
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hm.symm)
    exact Subsingleton.elim _ _
  set a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have hsplit (k : ℕ) : ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    simp [Finset.sum_range_succ', a]
  have hRecurrence (k i : ℕ) : a k (i + 1) = a (k + 1) (i + 1) + a (k + 1) i := by
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = k + i + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hSuccSumIdentity (k : ℕ) : (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, mul_left_comm, ← pow_succ', hm, mul_zero,
        add_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ => by rw [hRecurrence k i, add_mul])
  induction k with
  | zero => rw [pow_zero, one_mul, hsplit]; simp [a]
  | succ k ih => rw [pow_succ, mul_assoc, hSuccSumIdentity, ih]

end ArithBounds
