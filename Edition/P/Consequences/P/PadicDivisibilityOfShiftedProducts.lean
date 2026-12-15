/- Reading edition
Proves by induction that pᵏ⁺¹ divides y whenever it divides c and p²ᵏ⁺¹ divides y(y + c)
in the p-adic integers.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

private theorem ShiftedProduct.prime_dvd_of_dvd_shifted_product {R : Type*} [CommRing R] {q y c : R} (hq : Prime q)
    (hc : q ∣ c) (hyc : q ∣ y * (y + c)) : q ∣ y :=
  (hq.dvd_or_dvd hyc).elim id fun h => (dvd_add_left hc).1 h

theorem padic_product_divisibility : PadicProductDivisibility := by
  intro p _ y c k hc hyc
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  induction k generalizing y c with
  | zero =>
    rw [zero_add, pow_one] at hc ⊢
    rw [mul_zero, zero_add, pow_one] at hyc
    exact ShiftedProduct.prime_dvd_of_dvd_shifted_product hp hc hyc
  | succ k ih =>
    obtain ⟨c', rfl⟩ := (dvd_pow_self _ (by omega)).trans hc
    obtain ⟨y', rfl⟩ := ShiftedProduct.prime_dvd_of_dvd_shifted_product hp (dvd_mul_right _ _)
      ((dvd_pow_self _ (by omega)).trans hyc)
    have hp0 : (p : ℤ_[p]) ≠ 0 := hp.ne_zero
    rw [pow_succ', mul_dvd_mul_iff_left hp0] at hc ⊢
    have hTransform11 : (p : ℤ_[p]) ^ 2 * p ^ (2 * k + 1) ∣ p ^ 2 * (y' * (y' + c')) := by
      convert hyc using 1 <;> ring
    exact ih y' c' hc ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).1 hTransform11)

end ArithmeticResults
