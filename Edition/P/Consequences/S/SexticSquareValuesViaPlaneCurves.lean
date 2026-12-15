/- Reading edition
Establishes irreducibility and degree bounds for Y² − f and identifies its rational zeros
with square values to derive the sextic bound G(7).
-/

module
public import P.Consequences.S.SexticCurveGenusReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial Module ArithmeticResults.Curves2

private theorem sq_ne_squarefree_of_pos_degree {f g : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    g ^ 2 ≠ f := by
  rintro rfl
  rw [natDegree_pow, natDegree_eq_zero_of_isUnit (hf g (sq g).symm.dvd)] at hd
  exact hd.false

private theorem irreducible_sq_sub_squarefree {f : ℚ[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (X ^ 2 - C f : ℚ[X][X]) := by
  have hm : (X ^ 2 - C f : ℚ[X][X]).Monic := monic_X_pow_sub_C f two_ne_zero
  have h2 : (X ^ 2 - C f : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three h2.ge (by rw [h2]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hg
  exact sq_ne_squarefree_of_pos_degree hf hd hg

private theorem degree_le_six_of_sextic {f : ℚ[X]} (hf : f.natDegree = 6) :
    DegreeLe2 (X ^ 2 - C f : ℚ[X][X]) 6 := by
  refine ⟨by rw [natDegree_X_pow_sub_C]; norm_num, fun i => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp_all

private theorem quadratic_zero_set_eq_square_values (f : ℚ[X]) :
    {p : ℚ × ℚ | (X ^ 2 - C f : ℚ[X][X]).evalEval p.1 p.2 = 0} = superellipticPoints 2 f := by
  ext p
  simp [superellipticPoints, sub_eq_zero, evalEval_C]

theorem sextic_square_value_reduction : SexticSquareValueReduction := by
  intro hAuxInput2 hModel10 G hGrowthPrime f hf hsq
  have hd : 0 < f.natDegree := by omega
  obtain ⟨K, _, _, t, y, hm⟩ := hAuxInput2 ℚ (X ^ 2 - C f) (irreducible_sq_sub_squarefree hsq hd)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  obtain ⟨hc, hg⟩ := hModel10 ℚ K f t y hsq hf hm
  have h := hGrowthPrime 6 ℚ K (X ^ 2 - C f) t y hc hg hm (degree_le_six_of_sextic hf)
    (monic_X_pow_sub_C f two_ne_zero).isPrimitive
  rwa [quadratic_zero_set_eq_square_values, finrank_self] at h

end ArithmeticResults.HyperellipticHeights
