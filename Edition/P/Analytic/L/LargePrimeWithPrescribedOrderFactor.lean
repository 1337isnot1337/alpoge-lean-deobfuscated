/- Reading edition
For N ≥ 2 and positive n, finds arbitrarily large primes not dividing N such that the
multiplicative order of N modulo the prime equals n times an odd number.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.P.PrimitivePrimeDivisorsOfCyclotomicValues

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem exists_large_prime_order_odd_multiple {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, hjLower, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have hBLtJ : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have hNEightLe : n + 8 ≤ j := le_trans (le_max_right _ _) hjLower
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := exists_primitive_prime_divisor_cyclotomic hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have hNJNeZero : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨hNJNeZero⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have hCycRoot : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp hCycRoot
  have hNJNe : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have hNNeZero : (N : ZMod Q) ≠ 0 := hprim.ne_zero hNJNe
  have hOrderEq : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have hDvdSubOne : n * j ∣ Q - 1 := hOrderEq ▸ ZMod.orderOf_dvd_card_sub_one hNNeZero
  have hTwoLeQ : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) hDvdSubOne
  have hJLeNJ : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), hOrderEq⟩
  intro hQDvdN
  exact hNNeZero ((ZMod.natCast_eq_zero_iff N Q).mpr hQDvdN)

end

end RayNormReciprocity

end Deduction2
