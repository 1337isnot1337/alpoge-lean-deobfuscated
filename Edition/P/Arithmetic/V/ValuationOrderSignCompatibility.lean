/- Reading edition
Proves that for a nonzero element the valuation comparisons with 1 match the sign of the
negated multiplicative logarithm, using a lemma about the logarithm on WithZero of
multiplicative integers.
-/

module
public import P.Arithmetic.E.EllipticReductionHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain

private theorem withZero_log_compare_one_iff {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem order_valuation_compat : orderValuationCompat := by
  intro F _ _ v x hx
  have hWitness : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := withZero_log_compare_one_iff hWitness
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [projectiveVanishingOrder]

end ArithmeticCore.ProjectiveVanishingOrders
