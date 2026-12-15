/- Reading edition
Packages the twisted Laurent coefficient at a uniformizer as a k-linear functional and
characterizes an order lower bound at P by vanishing of all lower coefficients.
-/

import P.Arithmetic.V.VectorFieldLiftArithmetic

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) {P : Place5 k F} {z : F}

noncomputable def coeffLinear2 (co : LaurentExpansionAxioms) (hz : P.order3 z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := differentialCoeff X n z P i
  map_add' f g := by simp only [differentialCoeff, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [differentialCoeff, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem coeffLinear_apply (co : LaurentExpansionAxioms) (hz : P.order3 z = 1) (n i : ℤ) (q : F) : coeffLinear2 X co hz n i q = differentialCoeff X n z P i q := rfl

theorem orderGe_iff_coeffs_vanish (co : LaurentExpansionAxioms) (hz : P.order3 z = 1) (n i : ℤ) (q : F) :
    P.OrderAtLeast3 (i - n * X.K P) q ↔ ∀ l < i, differentialCoeff X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem graded_piece_mono (cl : FunctionFieldInputs) (n : ℤ) {E E' : Divisor2 k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  riemann_roch_space_mono cl.spaceMono (add_le_add_right h _)

end ArithmeticCore.ValuedFunctionFields.Conjugation
