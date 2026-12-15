/- Reading edition
Expresses the valuation order of a nonzero natural or rational number at a place above q
as its q-adic valuation times the order of q.
-/

import P.ExplicitBounds.W.WittLiftsAndLocalTowerCriteria

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.IdealPrimes
open NumberField IsDedekindDomain

namespace RationalValuationOrders

variable {L : Type} [Field L] [NumberField L]

theorem order_mul2 (w : Construction6.FinitePlace3 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    Construction6.negLogValuation w (a * b) =
    Construction6.negLogValuation w a + Construction6.negLogValuation w b := by
  unfold Construction6.negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem order_nat_cast_eq_zero_of_not_dvd {w : Construction6.FinitePlace3 L} {q : ℕ} (hq : Construction6.LiesAbovePrime w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    Construction6.negLogValuation w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have hValuationNatOne : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [Construction6.negLogValuation, hValuationNatOne]

theorem valuation_order_nat_eq_padic_mul {w : Construction6.FinitePlace3 L} {q : ℕ} (hq : Construction6.LiesAbovePrime w q) {n : ℕ} (hn
    : n ≠ 0) :
    Construction6.negLogValuation w (n : L) = padicValNat q n * Construction6.negLogValuation w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have hqNe : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hOrderPow : Construction6.negLogValuation w ((q : L) ^ k) = k * Construction6.negLogValuation w (q : L) := by
    unfold Construction6.negLogValuation
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, order_mul2 w (pow_ne_zero k hqNe) (Nat.cast_ne_zero.2 hm0), hOrderPow,
    order_nat_cast_eq_zero_of_not_dvd hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuation_order_rat_eq_padic_mul {w : Construction6.FinitePlace3 L} {q : ℕ} (hq : Construction6.LiesAbovePrime w q) {r : ℚ} (hr
    : r ≠ 0) :
    Construction6.negLogValuation w (r : L) = padicValRat q r * Construction6.negLogValuation w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : Construction6.negLogValuation w (r.num : L) = Construction6.negLogValuation w (r.num.natAbs : L) := by
    unfold Construction6.negLogValuation
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have hOrderRat : Construction6.negLogValuation w (r : L) = Construction6.negLogValuation w (r.num : L) -
      Construction6.negLogValuation w (r.den : L) := by
    rw [Rat.cast_def]
    unfold Construction6.negLogValuation
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [hOrderRat, habs, valuation_order_nat_eq_padic_mul hq hnum, valuation_order_nat_eq_padic_mul hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end RationalValuationOrders

end ArithBounds.ProjectiveEstimates.IdealPrimes
