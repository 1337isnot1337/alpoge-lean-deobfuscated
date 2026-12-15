/- Reading edition
Shows polynomial expressions in regular coordinates stay regular and preserve congruence
to their values at a point, and defines the rewriting of a bivariate polynomial as a
polynomial in one chosen variable.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus

open ArithmeticCore.ValuedFunctionFields

theorem order_ge_aeval_sub_eval {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (Q : Place5 k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.OrderAtLeast3 0 (v i)) (hWitness : ∀ i, Q.OrderAtLeast3 m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.OrderAtLeast3 m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.dualSpan k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.dualSpan k F Q m _ _ ?_ ?_
    · simpa using Q.bounded_mul67 hL.existence3 hg (hreg i)
    · simpa using Q.bounded_mul67 hL.existence3 (Q.ordGe_zero_algebraMap hL.valZero _) (hWitness i)

theorem regular_aeval_of_regular {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (hL : FunctionFieldInputs) (Q : Place5 k F) (v : Fin 2 → F) (hreg : ∀ i, Q.OrderAtLeast3 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.OrderAtLeast3 0 (MvPolynomial.aeval v g) := by
  have h := order_ge_aeval_sub_eval hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.dualSpan k F Q 0 _ _ h (Q.ordGe_zero_algebraMap hL.valZero _)

noncomputable def polyInVar {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus
