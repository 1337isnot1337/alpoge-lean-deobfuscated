/- Reading edition
Shows that all nonzero embedded p-torsion vectors reduce to infinity if multiplication by
a scalar outside 0 and ±1 preserves integral x-coordinates modulo the maximal ideal.
-/

module
public import P.Consequences.V.ValuationXCoordinateAdditionPart2
public import P.Consequences.C.CloseIntegralPointsReduceToInfinityPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma zero_reduces_to_infinity : reducesToInfinity val (0 : W.toAffine.Point) := Or.inl rfl

private lemma reducesToInfinity.neg' (hW : ShortGoodReductionModel val W) {T : W.toAffine.Point}
    (hT : reducesToInfinity val T) : reducesToInfinity val (-T) := by
  classical
  simpa using reducesToInfinity.sub2 hW zero_reduces_to_infinity hT

open Classical in
private lemma reducesToInfinity.add' (hW : ShortGoodReductionModel val W) {S T : W.toAffine.Point}
    (hS : reducesToInfinity val S) (hT : reducesToInfinity val T) :
    reducesToInfinity val (S + T) := by
  simpa using reducesToInfinity.sub2 hW hS (reducesToInfinity.neg' hW hT)

open Classical in
private lemma reducesToInfinity.nsmul2 (hW : ShortGoodReductionModel val W) {T : W.toAffine.Point}
    (hT : reducesToInfinity val T) (n : ℕ) : reducesToInfinity val (n • T) := by
  induction n with
  | zero => simpa using (zero_reduces_to_infinity : reducesToInfinity val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using reducesToInfinity.add' hW ih hT

open Classical in
private lemma reduces_to_infinity_of_smul (hW : ShortGoodReductionModel val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : reducesToInfinity val (e (d • a))) : reducesToInfinity val (e a) := by
  have hk := reducesToInfinity.nsmul2 hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem reduces_to_infinity_of_x_congruence (hW : ShortGoodReductionModel val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hNeNegOne : c ≠ -1)
    (hClose10 : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → reducesToInfinity val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [reducesToInfinity, not_or, not_lt] at hk'
  obtain ⟨hkLeft, hx1⟩ := hk'
  have heNeZero : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (hClose10 a hx1).le hx1)
  have hcSubOneNeZero : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hcAddOneNeZero : c + 1 ≠ 0 := fun h => hNeNegOne (eq_neg_of_add_eq_zero_left h)
  rcases sum_or_diff_reduces_to_infinity hW (heNeZero _ hca) hkLeft hx2 hx1 (hClose10 a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (reduces_to_infinity_of_smul hW e hcAddOneNeZero h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (reduces_to_infinity_of_smul hW e hcSubOneNeZero h)

end ArithmeticResults
