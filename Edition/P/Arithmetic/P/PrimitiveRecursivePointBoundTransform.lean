/- Reading edition
Proves that finite partial sums of a binary primitive recursive function are primitive
recursive and applies this to the transformed point bound.
-/

module
public import P.Arithmetic.E.ExplicitBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

namespace PointBoundTransformPrimrec

theorem primrec_sum_range_right {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have hPrimrec : Primrec₂ fun (δ : ℕ) (p : ℕ × ℕ) => p.2 + B δ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hB.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.const 0) hPrimrec
  refine hrec.of_eq fun δ n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end PointBoundTransformPrimrec

open PointBoundTransformPrimrec in
theorem primrec_point_bound_transform : PointBoundTransformPrimrec := by
  intro B hB
  have hS := primrec_sum_range_right hB
  have h : Primrec₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3))
      (hS.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact h.of_eq fun δ d => rfl

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
