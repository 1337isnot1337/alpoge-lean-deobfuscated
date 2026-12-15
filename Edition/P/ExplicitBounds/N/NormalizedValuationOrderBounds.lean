/- Reading edition
Establishes arithmetic laws for valuation orders, computes their restrictions to rational
numbers, and bounds normalized orders when an integer clears denominators of both inverse
elements.
-/

import P.ExplicitBounds.N.NormalizedValuationStatements

section

noncomputable section

namespace ArithBounds.ExponentStages

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem valuation_order_mul2 (w : Construction6.FinitePlace3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    Construction6.negLogValuation w (y * y') = Construction6.negLogValuation w y + Construction6.negLogValuation w y' := by
  unfold Construction6.negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem valuation_order_div2 (w : Construction6.FinitePlace3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    Construction6.negLogValuation w (y / y') = Construction6.negLogValuation w y - Construction6.negLogValuation w y' := by
  have h := valuation_order_mul2 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem valuation_order_pow (w : Construction6.FinitePlace3 L) (y : L) (n : ℕ) : Construction6.negLogValuation w (y ^ n) = n *
    Construction6.negLogValuation w y := by
  unfold Construction6.negLogValuation
  rw [map_pow, WithZero.log_pow]
  ring

theorem local_abs_neg (w : Construction6.FinitePlace3 L) (y : L) : Construction6.negLogValuation w (-y) =
    Construction6.negLogValuation w y := by
  unfold Construction6.negLogValuation
  rw [Valuation.map_neg]

theorem valuation_order_sign_iff (w : Construction6.FinitePlace3 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ Construction6.negLogValuation w y) ∧ (w.valuation L y = 1 ↔
        Construction6.negLogValuation w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold Construction6.negLogValuation
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_int_eq_one_of_not_dvd2 {w : Construction6.FinitePlace3 L} {q : ℕ} (hw :
    Construction6.LiesAbovePrime w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuation_order_prime_pos2 {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) : 0 <
    Construction6.negLogValuation w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := valuation_order_sign_iff w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem valuation_order_nat_zero_of_not_dvd {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    Construction6.negLogValuation w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (valuation_order_sign_iff w hm0).2.1 ?_
  exact_mod_cast valuation_int_eq_one_of_not_dvd2 hw (u := m) (by exact_mod_cast hm)

theorem valuation_order_nat {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) {n : ℕ}
    (hn : n ≠ 0) :
    Construction6.negLogValuation w (n : L) = padicValNat q n * Construction6.negLogValuation w (q : L) := by
  have hqNotDvdOrdCompl : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ hqNotDvdOrdCompl (h ▸ dvd_zero q)
  have hqNeZero : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, valuation_order_mul2 w (pow_ne_zero _ hqNeZero) hm0, valuation_order_pow,
    valuation_order_nat_zero_of_not_dvd hw hqNotDvdOrdCompl, Nat.factorization_def n hw.1, add_zero]

theorem valuation_order_int {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) {m : ℤ}
    (hm : m ≠ 0) :
    Construction6.negLogValuation w (m : L) = padicValInt q m * Construction6.negLogValuation w (q : L) := by
  have key : Construction6.negLogValuation w (m : L) = Construction6.negLogValuation w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, local_abs_neg]
  rw [key, valuation_order_nat hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem valuation_order_rat {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) {a : ℚ}
    (ha : a ≠ 0) :
    Construction6.negLogValuation w (a : L) = padicValRat q a * Construction6.negLogValuation w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuation_order_div2 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuation_order_int hw hnum, valuation_order_nat hw a.den_nz, padicValRat]
  ring

theorem valuation_le_one_of_is_integral (w : Construction6.FinitePlace3 L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem normalized_valuation_order_properties : normalizedValuationLaws := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < Construction6.negLogValuation w (q : L) := Int.cast_pos.2 (valuation_order_prime_pos2 hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Construction6.normalizedOrder, valuation_order_rat hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [Construction6.normalizedOrder, Construction6.normalizedOrder, Construction6.normalizedOrder,
      valuation_order_mul2 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_order_sign_iff w hy
    rw [h1, h2, Construction6.normalizedOrder, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem abs_normalized_order_le_padicValInt : normalizedValuationBound := by
  intro L _ _ w q v y y' hw hvNe hyy' hy hy'
  have hvCastNeZero : (v : L) ≠ 0 := Int.cast_ne_zero.2 hvNe
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have hyNe := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ Construction6.negLogValuation w (v : L) +
      Construction6.negLogValuation w z :=
    fun z hz h ↦ valuation_order_mul2 w hvCastNeZero hz ▸
      (valuation_order_sign_iff w (mul_ne_zero hvCastNeZero hz)).1.1
        (valuation_le_one_of_is_integral w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' hyNe hy'
  have h3 : Construction6.negLogValuation w y + Construction6.negLogValuation w y' = 0 := by
    rw [← valuation_order_mul2 w hy0 hyNe, hyy']
    simp [Construction6.negLogValuation]
  rw [valuation_order_int hw hvNe] at h1 h2
  have hAbsValLe : |Construction6.negLogValuation w y| ≤ (padicValInt q v : ℤ) * Construction6.negLogValuation w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < Construction6.negLogValuation w (q : L) := Int.cast_pos.2 (valuation_order_prime_pos2 hw)
  rw [Construction6.normalizedOrder, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast hAbsValLe

end ArithBounds.ExponentStages
