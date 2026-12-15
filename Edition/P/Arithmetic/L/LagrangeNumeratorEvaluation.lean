/- Reading edition
Evaluates a sum of weighted Lagrange numerators at a node by eliminating every summand
except the one indexed by that node.
-/

module
public import P.Arithmetic.P.PowerSumFiltrationWittRepresentation

@[expose] public section

open scoped BigOperators
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial

theorem exists_poly_dim_le_sum_eval_add : lagrangeEvalStatement := by
  intro R ι _ _ _ θ a i
  rw [eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end ArithmeticCore.UniformSelection.Loc
