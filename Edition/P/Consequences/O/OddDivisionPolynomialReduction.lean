/- Reading edition
Identifies the squared division polynomial at an odd index with the square of the
preliminary polynomial and applies a multiplication formula to nonzero points.
-/

module

public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve Polynomial

private lemma psi_sq_eq_pre_psi_sq_of_odd {K : Type} [Field K] (W : WeierstrassCurve K) {n : ℕ}
    (hn : Odd n) : W.ΨSq (n : ℤ) = W.preΨ (n : ℤ) ^ 2 := by
  simp [ΨSq_ofNat, preΨ_ofNat, Nat.not_even_iff_odd.mpr hn]

theorem odd_division_of_mul_formula : MultiplicationToDivisionCriterion := by
  classical
  intro h K _ W P n _ hn _ hP
  cases P with
  | zero => exact absurd rfl hP
  | @some x y hxy =>
    have key := (h K W x y hxy (n : ℤ)).1
    rw [natCast_zsmul, psi_sq_eq_pre_psi_sq_of_odd W hn, eval_pow,
      pow_eq_zero_iff two_ne_zero] at key
    simpa [Affine.Point.xRep_some] using key

end ArithmeticResults
