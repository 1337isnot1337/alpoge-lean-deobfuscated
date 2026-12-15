/- Reading edition
P.M75139 · Can x, x + 1, x + 2 and y, y + 1, y + 2 have the same radicals?

Let 0 < x < y and rad(x + i) = rad(y + i) for i = 0, 1, 2. Assume the abc inequality for coprime
positive integers at ε = 1/2 with constant K. The result is y ≤ K².

If a prime p divides y + i, it also divides x + i, because the radicals are equal. So p divides
the difference y − x (source lines 23–25). This holds for i = 0, 1, 2, and therefore
rad(y(y + 1)(y + 2)) divides y − x (lines 19–31). Since x < y, the difference is positive, and
the radical is at most y − x ≤ y (lines 18–19 and 42–44).

The three consecutive integers also form an abc triple,
  1 + y(y + 2) = (y + 1)²
(lines 37–39). With the bound for the radical, abc gives y² ≤ (y + 1)² ≤ K y^(3/2), so √y ≤ K
(lines 51–63).

For x = 2 and y = 8 the radicals agree at i = 0 and i = 1: they are 2, 2 and 3, 3. The primes 2
and 3 of 8 · 9 do divide 8 − 2 = 6. At i = 2 they differ, since rad(4) = 2 and rad(10) = 10.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem prime_dvd_of_radical_eq {m n p : ℕ} (h : abcRadical m = abcRadical n) (hp : p.Prime)
    (hpn : p ∣ n) (hn : n ≠ 0) : p ∣ m := by
  have hpr : p ∣ abcRadical n := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)
  exact hpr.trans (h ▸ Nat.prod_primeFactors_dvd m)

private theorem radical_triple_product_le_gap {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : ∀ i ≤ 2, abcRadical (x + i) = abcRadical (y + i)) :
    abcRadical (1 * (y * (y + 2)) * (y + 1) ^ 2) ≤ y - x := by
  have hd : y - x ≠ 0 := by omega
  refine Nat.le_of_dvd (by omega) ((Finset.prod_dvd_prod_of_subset _ _ _ ?_).trans
    (Nat.prod_primeFactors_dvd (y - x)))
  intro p hp
  obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
  have key : ∀ i ≤ 2, p ∣ y + i → p ∣ y - x := fun i hi hpi => by
    have := prime_dvd_of_radical_eq (h i hi) hp hpi (by omega)
    simpa [show y + i - (x + i) = y - x by omega] using Nat.dvd_sub hpi this
  refine Nat.mem_primeFactors.2 ⟨hp, ?_, hd⟩
  rw [one_mul, hp.dvd_mul, hp.dvd_mul] at hpd
  rcases hpd with (hpd | hpd) | hpd
  · exact key 0 (by norm_num) hpd
  · exact key 2 le_rfl hpd
  · exact key 1 (by norm_num) (hp.dvd_of_dvd_pow hpd)

theorem radical_agreement_bound : RadicalTripleBoundOfNaturalAbc := by
  intro _ K habc x y hx hxy h
  have hr := radical_triple_product_le_gap hx hxy h
  have hy : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  have hle := habc 1 (y * (y + 2)) ((y + 1) ^ 2) one_pos
    (Nat.mul_pos (hx.trans hxy) (by omega))
    (Nat.coprime_one_left _) (by ring)
  set r : ℝ := (abcRadical (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ)
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hRLeY : r ≤ y := by
    have : (abcRadical (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ) ≤ ((y - x : ℕ) : ℝ) := by exact_mod_cast hr
    exact this.trans (by exact_mod_cast Nat.sub_le y x)
  push_cast at hle
  have hK : 0 < K := by
    by_contra hK
    have : K * r ^ (1 + 1 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hK) (Real.rpow_nonneg hr0 _)
    nlinarith
  have hRpowEq : (y : ℝ) ^ (1 + 1 / 2 : ℝ) = y * √y := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.2 hy
  have hsq := Real.mul_self_sqrt hy.le
  have hYSqLe : (y : ℝ) * y ≤ K * (y * √y) := by
    calc (y : ℝ) * y ≤ ((y : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ K * r ^ (1 + 1 / 2 : ℝ) := hle
      _ ≤ K * (y * √y) := by
        rw [← hRpowEq]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 hRLeY (by norm_num)) hK.le
  have hsK : √y ≤ K := by
    have : √y * (y * √y) ≤ K * (y * √y) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  calc (y : ℝ) = √y ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsK 2

end ArithmeticResults
