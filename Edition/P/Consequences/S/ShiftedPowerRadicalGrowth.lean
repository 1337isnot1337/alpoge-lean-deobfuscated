/- Reading edition
P.M99474 · From an upper bound for aⁿ to a lower bound for rad(aⁿ + b)

Fix a ≥ 2, b ≠ 0 and δ > 0. The hypothesis is the inequality of P.M29486 for every ε > 0, with
some constant K for each ε. The result is a constant c > 0 such that
  rad(aⁿ + b) ≥ c a^(n(1 − δ)) for every n with aⁿ + b ≠ 0.

Take ε = δ and write R = rad(aⁿ + b). The hypothesis reads aⁿ ≤ D R^(1 + δ) with
  D = max(K, 1) |b| (a |b|)^(1 + δ)
(source lines 21–29). The maximum with 1 makes D positive, which the next step needs. D does
not depend on n.

Choose c = D^(−1/(1 + δ)) (lines 18–19). The (1 + δ)-th power of the claim is
  D⁻¹ a^(n(1 − δ)(1 + δ)) ≤ R^(1 + δ).
Here (1 − δ)(1 + δ) = 1 − δ² ≤ 1 and a ≥ 1, so the left side is at most D⁻¹ aⁿ. This is at
most R^(1 + δ) by the inequality above (lines 31–38). So ε = δ works for every δ > 0.

P.M40797 uses the result with δ = 1/4, and P.M28789 uses it with b = −1 and δ = 1/2.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem shifted_power_radical_lower_of_inequality : ShiftedPowerRadicalLowerOfInequality := by
  intro h a ha b hb δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  have hb' : 0 < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  have hOneLeA : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hD : 0 < max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ) := by positivity
  refine ⟨(max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ)) ^ (-(1 + δ)⁻¹),
    by positivity, fun n hn => ?_⟩
  have hr : (0 : ℝ) ≤ integerRadical ((a : ℤ) ^ n + b) := Nat.cast_nonneg _
  have key : (a : ℝ) ^ n ≤ max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)|) ^ (1 + δ) *
      (integerRadical ((a : ℤ) ^ n + b) : ℝ) ^ (1 + δ) := by
    calc (a : ℝ) ^ n
        ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * integerRadical ((a : ℤ) ^ n + b)) ^ (1 + δ) :=
          hK a b n ha hb hn
      _ ≤ max K 1 * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * integerRadical ((a : ℤ) ^ n + b)) ^ (1 + δ) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by rw [Real.mul_rpow (by positivity) hr]; ring
  have hδ1 : 0 < 1 + δ := by linarith
  rw [← Real.rpow_le_rpow_iff (by positivity) hr hδ1, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hD.le, ← Real.rpow_mul (by positivity),
    show -(1 + δ)⁻¹ * (1 + δ) = -1 by field_simp, Real.rpow_neg_one, inv_mul_le_iff₀ hD]
  have hNDeltaNonneg : (0 : ℝ) ≤ n * δ ^ 2 := by positivity
  calc (a : ℝ) ^ ((n : ℝ) * (1 - δ) * (1 + δ)) ≤ (a : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hOneLeA (by nlinarith)
    _ = (a : ℝ) ^ n := Real.rpow_natCast _ _
    _ ≤ _ := key

end ArithmeticResults
