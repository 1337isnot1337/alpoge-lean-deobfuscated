/- Reading edition
Shows that if t − c has positive order at a place then evaluating aeval t p at that place
yields p(c), assuming the curve function field hypotheses.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.TraceEvalSum

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped Classical

theorem val_aeval_eq_eval_of_order_ge_one {k L : Type} [Field k] [Field L] [Algebra k L] [IsCurveFunctionField k L] (hC : FunctionFieldInputs)
    (P : Place5 k L) {t : L} {c : k} (ht : P.OrderAtLeast3 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have hUpperTail : P.OrderAtLeast3 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.dualSpan k L P 0 _ _ (P.bounded_mono232 (by norm_num) ht) (P.ordGe_zero_algebraMap hC.valZero c)
  have hq : ∀ q : k[X], P.OrderAtLeast3 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.ordGe_zero_algebraMap hC.valZero a
    | add p q hp hq => simpa using hC.dualSpan k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.bounded_mul67 hC.existence3 h hUpperTail
      simpa [pow_succ, mul_assoc] using this
  apply P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.bounded_mul67 hC.existence3 ht (hq _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.TraceEvalSum
