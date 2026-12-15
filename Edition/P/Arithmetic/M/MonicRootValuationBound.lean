/- Reading edition
Shows that a common valuation exponent bound for the coefficients of a monic polynomial
also bounds each of its roots.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section
namespace ArithmeticCore.Complete2.TranscendenceDenominatorExists

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_bound_of_monic_root {b : ι → K} {e : ℕ} {p : Polynomial K} (hp : p.Monic) {f : K} (hf : p.eval f = 0)
    (hc : ∀ j, IsValuativelyBounded k b e (p.coeff j)) : IsValuativelyBounded k b e f := by
  intro O hO B hB hb
  by_contra hlt
  rw [not_le] at hlt
  have hd : p.natDegree ≠ 0 := by
    intro h
    rw [hp.natDegree_eq_zero] at h
    simp [h] at hf
  have h1 : 1 < O.valuation f := lt_of_le_of_lt (one_le_pow₀ hB) hlt
  have hpos : 0 < O.valuation f := zero_lt_one.trans h1
  have key : f ^ p.natDegree + ∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j = 0 := by
    rw [← hf, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have hsum : O.valuation (∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j) < O.valuation f ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hpos.ne') fun j hj => ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    calc O.valuation (p.coeff j) * O.valuation f ^ j ≤ B ^ e * O.valuation f ^ j :=
          by gcongr; exact hc j O hO B hB hb
      _ < O.valuation f * O.valuation f ^ j := mul_lt_mul_of_pos_right hlt (pow_pos hpos _)
      _ = O.valuation f ^ (j + 1) := (pow_succ' _ _).symm
      _ ≤ O.valuation f ^ p.natDegree := pow_le_pow_right₀ h1.le (Finset.mem_range.mp hj)
  have hneg : f ^ p.natDegree = -∑ j ∈ Finset.range p.natDegree, p.coeff j * f ^ j :=
    eq_neg_of_add_eq_zero_left key
  have := congrArg O.valuation hneg
  rw [Valuation.map_neg, Valuation.map_pow] at this
  exact (lt_irrefl _) (this ▸ hsum)

end ArithmeticCore.Complete2.TranscendenceDenominatorExists
