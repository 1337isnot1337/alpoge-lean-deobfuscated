/- Reading edition
For a short Weierstrass model with good reduction at a valuation, shows that two integral
points with congruent x-coordinates have a sum or difference that reduces to the point at
infinity.
-/

module
public import P.Consequences.W.WeierstrassSumDifferenceXIdentitiesPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma neg_discr_eq_linear_combination (hW : ShortGoodReductionModel val W) (x y : K) :
    -W.Δ = 4 * (4 * (3 * x ^ 2 + 4 * W.a₄) * xProductNumerator W x y +
      -(3 * x ^ 3 - 5 * W.a₄ * x - 27 * W.a₆) * xSumNumerator W x y +
      (y - x) * -(4 * (3 * x ^ 2 + 4 * W.a₄) * (x ^ 2 * (y + x) - 2 * W.a₄ * x - 4 * W.a₆) +
        -(3 * x ^ 3 - 5 * W.a₄ * x - 27 * W.a₆) * (2 * x * (y + 2 * x) + 2 * W.a₄))) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, xSumNumerator, xProductNumerator, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  ring

private lemma val_le_one_of_mem_integer {z : K} (h : z ∈ val.integer) : val z ≤ 1 := h

private lemma x_rep_eq_of_ne_zero {T : W.toAffine.Point} (hT : T ≠ 0) : T.xRep = ![T.xRep 0, 1] := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (hT rfl).elim
  · simp [Affine.Point.xRep]
open Classical in
theorem sum_or_diff_reduces_to_infinity (hW : ShortGoodReductionModel val W) {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hxP : val (P.xRep 0) ≤ 1) (hxQ : val (Q.xRep 0) ≤ 1)
    (hPQ : val (P.xRep 0 - Q.xRep 0) < 1) :
    reducesToInfinity val (P + Q) ∨ reducesToInfinity val (P - Q) := by
  by_cases hx : P.xRep 0 = Q.xRep 0
  · rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (P := P) (Q := Q)
        (by rw [x_rep_eq_of_ne_zero hP, x_rep_eq_of_ne_zero hQ, hx]) with h | h
    · exact Or.inr (Or.inl (by rw [h, sub_self]))
    · exact Or.inl (Or.inl (by rw [h, neg_add_cancel]))
  obtain ⟨hs, ht⟩ := x_add_sub_sum_and_product W hP hQ hx
  by_contra hcon
  simp only [reducesToInfinity, not_or, not_lt] at hcon
  obtain ⟨⟨-, hX⟩, -, hX'⟩ := hcon
  have hU : val ((P.xRep 0 - Q.xRep 0) ^ 2) < 1 := by
    rw [pow_two, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ.le) hPQ
  have hs' : val (xSumNumerator W (P.xRep 0) (Q.xRep 0)) < 1 := by
    rw [← hs, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((val.map_add _ _).trans (max_le hX hX'))) hU
  have ht' : val (xProductNumerator W (P.xRep 0) (Q.xRep 0)) < 1 := by
    rw [← ht, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hX hX')) hU
  have hx1 : P.xRep 0 ∈ val.integer := hxP
  have hx2 : Q.xRep 0 ∈ val.integer := hxQ
  have ha4 : W.a₄ ∈ val.integer := hW.valA4Le
  have haSix2 : W.a₆ ∈ val.integer := hW.valA6Le
  have hyx : val (Q.xRep 0 - P.xRep 0) < 1 := by rwa [Valuation.map_sub_swap]
  have hint : val (4 * (3 * P.xRep 0 ^ 2 + 4 * W.a₄) * xProductNumerator W (P.xRep 0) (Q.xRep 0) +
      -(3 * P.xRep 0 ^ 3 - 5 * W.a₄ * P.xRep 0 - 27 * W.a₆) * xSumNumerator W (P.xRep 0) (Q.xRep 0) +
      (Q.xRep 0 - P.xRep 0) * -(4 * (3 * P.xRep 0 ^ 2 + 4 * W.a₄) *
        (P.xRep 0 ^ 2 * (Q.xRep 0 + P.xRep 0) - 2 * W.a₄ * P.xRep 0 - 4 * W.a₆) +
        -(3 * P.xRep 0 ^ 3 - 5 * W.a₄ * P.xRep 0 - 27 * W.a₆) *
          (2 * P.xRep 0 * (Q.xRep 0 + 2 * P.xRep 0) + 2 * W.a₄))) < 1 := by
    refine val.map_add_lt (val.map_add_lt ?_ ?_) ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_one_of_mem_integer (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) ht'
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (val_le_one_of_mem_integer (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) hs'
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_one_of_mem_integer (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) hyx
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, hW.discr_quadratic_eq_roots, one_mul]
  have hΔ := congrArg val (neg_discr_eq_linear_combination hW (P.xRep 0) (Q.xRep 0))
  rw [Valuation.map_neg, hW.deltaEq, map_mul, h4, one_mul] at hΔ
  exact (lt_irrefl (1 : WithZero (Multiplicative ℤ))) (hΔ ▸ hint)

end ArithmeticResults
