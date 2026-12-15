/- Reading edition
Proves that adding a point whose x-coordinate has valuation above one to a point with
integral x-coordinate yields integral x-coordinate, and that the large-valuation subset is
closed under subtraction.
-/

module
public import P.Consequences.W.WeierstrassSumDifferenceXIdentitiesPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma le_one_of_mul_le_self {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem x_valuation_add_le_one (hW : ShortGoodReductionModel val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with hxDef3
  set y := Q.xRep 0 with hyDef
  set a := val x with haDef
  have hOneLeA : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans hOneLeA
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have hALeSq : a ≤ a * a := le_mul_of_one_le_left' hOneLeA
  have hOneLeMulSelf : 1 ≤ a * a := hOneLeA.trans hALeSq
  have h2 : val (2 : K) = 1 := hW.valTwo
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have hB4 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have hB6 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have hB8 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have hValMulLe : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have hVal2A4 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.valA4Le
  have hVal4A6 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.valA6Le
  have hs : val (xSumNumerator W x y) ≤ a * a := by
    unfold xSumNumerator
    rw [hb₂, hB4, hB6]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum hValMulLe
    · simp
    · rw [map_mul]
      exact (mul_le_mul' hVal2A4 hsum).trans (by rw [one_mul]; exact hALeSq)
    · exact hVal4A6.trans hOneLeMulSelf
  have ht : val (xProductNumerator W x y) ≤ a * a := by
    unfold xProductNumerator
    rw [hB4, hB6, hB8]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' hValMulLe hValMulLe
    · rw [map_mul]
      exact (mul_le_mul' hVal2A4 hValMulLe).trans (by rw [one_mul]; exact hALeSq)
    · rw [map_mul]
      exact (mul_le_mul' hVal4A6 hsum).trans (by rw [one_mul]; exact hALeSq)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.valA4Le hW.valA4Le).trans (by rw [one_mul]; exact hOneLeMulSelf)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have haSqNeZero : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := x_add_sub_sum_and_product W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have hValSumLe : val (X + X') ≤ 1 := by
    refine le_one_of_mul_le_self haSqNeZero ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have hValProdLe : val (X * X') ≤ 1 := by
    refine le_one_of_mul_le_self haSqNeZero ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at hValProdLe
    exact (one_lt_mul'' hX hX).not_ge hValProdLe
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at hValSumLe
    exact (hX.trans_le (le_max_left _ _)).not_ge hValSumLe

open Classical in
theorem reducesToInfinity.sub2 (hW : ShortGoodReductionModel val W) {S T : W.toAffine.Point}
    (hS : reducesToInfinity val S) (hT : reducesToInfinity val T) :
    reducesToInfinity val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have hTNeZero : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold reducesToInfinity at hST
  push Not at hST
  obtain ⟨hSPart, hSTBound⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at hSTBound
    exact hT.not_ge hSTBound
  · have e : T + (S - T) = S := by abel
    have h := x_valuation_add_le_one hW            hTNeZero hSPart hT hSTBound
    rw [e] at h
    exact hS.not_ge h

end ArithmeticResults
