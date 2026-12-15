/- Reading edition
Proves that the integer valuation order at a finite place of a number field is additive,
scales with powers and ignores signs, and relates to p-adic valuations of rationals above
a prime.
-/

import P.ExplicitBounds.B.BoundedExponentStageIndices
import P.ExplicitBounds.N.NormalizedValuationStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.ValuationBounds3.ValuationOrderProof
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuationLog_mul (w : Construction6.FinitePlace3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    Construction6.negLogValuation w (y * y') = Construction6.negLogValuation w y + Construction6.negLogValuation w y' := by
  unfold Construction6.negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem valuationLog_div (w : Construction6.FinitePlace3 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    Construction6.negLogValuation w (y / y') = Construction6.negLogValuation w y - Construction6.negLogValuation w y' := by
  have h := valuationLog_mul w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem valuation_order_pow2 (w : Construction6.FinitePlace3 L) (y : L) (n : ℕ) : Construction6.negLogValuation w (y
    ^ n) = n * Construction6.negLogValuation w y := by
  unfold Construction6.negLogValuation
  rw [map_pow, WithZero.log_pow]
  ring

private theorem valuation_order_neg2 (w : Construction6.FinitePlace3 L) (y : L) : Construction6.negLogValuation w (-y) =
    Construction6.negLogValuation w y := by
  unfold Construction6.negLogValuation
  rw [Valuation.map_neg]

private theorem valuation_le_one_iff2 (w : Construction6.FinitePlace3 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ Construction6.negLogValuation w y) ∧ (w.valuation L y = 1 ↔
        Construction6.negLogValuation w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold Construction6.negLogValuation
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuationLog_prime_pos {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    : 0 < Construction6.negLogValuation w (q : L) := by
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_le_one_iff2 w hqNeZero4
  have h1 := h.1.1 hlt.le
  have h2 : Construction6.negLogValuation w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem valuationLog_natCast_eq_zero {w : Construction6.FinitePlace3 L} {q : ℕ} (hw :
    Construction6.LiesAbovePrime w q) {m : ℕ} (hm : ¬ q ∣ m) :
    Construction6.negLogValuation w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuation_le_one_iff2 w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem valuationLog_natCast {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    {n : ℕ} (hn : n ≠ 0) :
    Construction6.negLogValuation w (n : L) = padicValNat q n * Construction6.negLogValuation w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hQNotDvdOrdCompl : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at hQNotDvdOrdCompl
    exact hQNotDvdOrdCompl (dvd_zero q)
  have hqNeZero4 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuationLog_mul w (pow_ne_zero _ hqNeZero4) hm0, valuation_order_pow2,
    valuationLog_natCast_eq_zero hw hQNotDvdOrdCompl, Nat.factorization_def n hw.1, add_zero]

private theorem valuationLog_intCast {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    {m : ℤ} (hm : m ≠ 0) :
    Construction6.negLogValuation w (m : L) = padicValInt q m * Construction6.negLogValuation w (q : L) := by
  have key : Construction6.negLogValuation w (m : L) = Construction6.negLogValuation w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuation_order_neg2]
  rw [key, valuationLog_natCast hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem valuationLog_ratCast {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    {a : ℚ} (ha : a ≠ 0) :
    Construction6.negLogValuation w (a : L) = padicValRat q a * Construction6.negLogValuation w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuationLog_div w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuationLog_intCast hw hnum, valuationLog_natCast hw a.den_nz, padicValRat]
  ring

end ArithBounds.ProjectiveEstimates.ValuationBounds3.ValuationOrderProof

namespace ArithBounds.ProjectiveEstimates.ValuationBounds3
open NumberField IsDedekindDomain ValuationOrderProof

theorem valuation_order_statement_holds : ExponentStages.normalizedValuationLaws := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < Construction6.negLogValuation w (q : L) := Int.cast_pos.2 (valuationLog_prime_pos hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold Construction6.normalizedOrder
    rw [valuationLog_ratCast hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold Construction6.normalizedOrder
    rw [valuationLog_mul w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_le_one_iff2 w hy
    unfold Construction6.normalizedOrder
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end ArithBounds.ProjectiveEstimates.ValuationBounds3
