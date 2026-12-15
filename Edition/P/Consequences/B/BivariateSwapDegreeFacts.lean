/- Reading edition
Shows the variable swap of a bivariate polynomial has degree at most n exactly when every
coefficient does, and collects swap facts on bidegree, involutivity, irreducibility and
evaluation.
-/

module

public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.Curves2

private lemma coeff_coeff_swap {R : Type*} [CommRing R] (G : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private lemma swap_nat_degree_le_iff {R : Type*} [CommRing R] (G : R[X][X]) (n : ℕ) :
    (Bivariate.swap G).natDegree ≤ n ↔ ∀ i, (G.coeff i).natDegree ≤ n := by
  simp only [natDegree_le_iff_coeff_eq_zero, Polynomial.ext_iff, coeff_coeff_swap, coeff_zero]
  exact ⟨fun h i N hN => h N hN i, fun h N hN i => h i N hN⟩

theorem bidegree_swap_properties : BivariateSwapProperties := by
  intro K _ G
  refine ⟨fun n => ?_, Bivariate.swap_swap_apply G, fun h => h.map Bivariate.swap,
    fun x y => ?_⟩
  · rw [swap_nat_degree_le_iff]
    rfl
  · rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap]

end ArithmeticResults.HyperellipticHeights
