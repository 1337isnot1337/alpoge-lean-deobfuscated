/- Reading edition
Constructs reduction of points on short Weierstrass curves over Laurent series and uses
addition compatibility to specialize prime torsion multiples in the special j family.
-/

module

public import P.Consequences.S.SpecialJTorsionInvariantExpansion
public import P.Consequences.L.LaurentIntegralityAndShortWeierstrass

@[expose] public section

namespace ArithmeticResults

open PowerSeries WeierstrassCurve
open scoped Classical
open LaurentOrderLemmas

section Family

variable {K : Type} [Field K] [CharZero K]

private structure ShortWeierstrassGoodReduction (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  hShortForm : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  hA4Reduction : IsPowerSeriesConst W.a₄ W₀.a₄
  hA6Reduction : IsPowerSeriesConst W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma short_weierstrass_equation {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma ShortWeierstrassGoodReduction.reduction_equation (hg : ShortWeierstrassGoodReduction W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : IsPowerSeriesConst x a) (hy : IsPowerSeriesConst y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).unique2 (by
    rw [short_weierstrass_equation hg.short h]
    exact ((hx.pow 3).add (hg.hA4Reduction.mul hx)).add hg.hA6Reduction)

private lemma ShortWeierstrassGoodReduction.nonsingular_of_reduced_coords (hg : ShortWeierstrassGoodReduction W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : IsPowerSeriesConst x a) (hy : IsPowerSeriesConst y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.reduction_equation h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.hShortForm
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma ShortWeierstrassGoodReduction.order_nonneg_y_of_x (hg : ShortWeierstrassGoodReduction W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : OrderAtLeast2 0 x) : OrderAtLeast2 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [OrderAtLeast2])
  obtain ⟨o, ho⟩ := exists_orderTop_eq hy0
  have hrhs : OrderAtLeast2 0 (y ^ 2) := by
    rw [short_weierstrass_equation hg.short h]
    have hxr := isPowerSeriesConst_of_orderAtLeast_zero hx
    exact (((hxr.pow 3).add (hg.hA4Reduction.mul hxr)).add hg.hA6Reduction).orderAtLeast_zero2
  unfold OrderAtLeast2 at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def reducePoint (hg : ShortWeierstrassGoodReduction W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : OrderAtLeast2 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.nonsingular_of_reduced_coords h.1 (isPowerSeriesConst_of_orderAtLeast_zero hx)
        (isPowerSeriesConst_of_orderAtLeast_zero (hg.order_nonneg_y_of_x h.1 hx)))
    else 0

private lemma reduce_point_of_reduced_coords (hg : ShortWeierstrassGoodReduction W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : IsPowerSeriesConst x a)
    (hy : IsPowerSeriesConst y b) : reducePoint hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [reducePoint, hx.orderAtLeast_zero2, ↓reduceDIte]

private lemma reduce_point_of_x_pole (hg : ShortWeierstrassGoodReduction W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ OrderAtLeast2 0 x) :
    reducePoint hg (.some x y h) = 0 := by
  simp only [reducePoint, hx, ↓reduceDIte]

private lemma reduce_add_of_integral_coords (hg : ShortWeierstrassGoodReduction W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (hTwoAux2 : W₀.toAffine.Nonsingular a₂ b₂) (hxOneReduction : IsPowerSeriesConst x₁ a₁) (hyOneReduction : IsPowerSeriesConst y₁ b₁)
    (hxTwoReduction : IsPowerSeriesConst x₂ a₂) (hyTwoReduction : IsPowerSeriesConst y₂ b₂) :
    reducePoint hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ hTwoAux2 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have e₂ := short_weierstrass_equation hg.short h₂.1
  have hSphere := hg.reduction_equation h₁.1 hxOneReduction hyOneReduction
  have hReductionAuxiliary := hg.reduction_equation h₂.1 hxTwoReduction hyTwoReduction
  have r2 : IsPowerSeriesConst (2 : LaurentSeries K) 2 := by simpa using isPowerSeriesConst_natCast (K := K) 2
  have hThreeConst : IsPowerSeriesConst (3 : LaurentSeries K) 3 := by simpa using isPowerSeriesConst_natCast (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [negY_of_short hg.hShortForm]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [negY_of_short hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [negY_of_short hg.short])]
    apply reduce_point_of_x_pole
    rw [addX_of_short hg.short, sub_sub]
    obtain ⟨n, d, c, hs, hDenom, hc, hdConst, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ IsPowerSeriesConst n c ∧ c ≠ 0 ∧ IsPowerSeriesConst d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have hYEq : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have hbEq15 : b₁ = b₂ := hyOneReduction.unique2 (by rw [hYEq]; exact hyTwoReduction)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination hbEq15 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, slope_of_short_doubling hg.short hx hy,
          (hThreeConst.mul (hxOneReduction.pow 2)).add hg.hA4Reduction,
          hg.separable a₁ (by rw [hb] at hSphere; linear_combination -hSphere),
          by simpa [hb] using r2.mul hyOneReduction, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.ne_zero4 two_ne_zero)
        exact hy (by rw [← hYEq, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have hdConst : IsPowerSeriesConst (x₁ - x₂) 0 := by simpa [H₀.1] using hxOneReduction.sub2 hxTwoReduction
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have hSumConst2 : IsPowerSeriesConst (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((hxOneReduction.pow 2).add (hxOneReduction.mul hxTwoReduction)).add (hxTwoReduction.pow 2)).add hg.hA4Reduction
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at hSphere; linear_combination -hSphere)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (hSumConst2.unique2 (by rw [h]; exact isPowerSeriesConst_zero))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, hSumConst2, hc,
            by simpa [hb, hb₂] using hyOneReduction.add hyTwoReduction, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, hyOneReduction.sub2 hyTwoReduction, ?_, hdConst, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact not_integral_sq_quot_sub hDenom hc hdConst hd (hxOneReduction.add hxTwoReduction)
  · have hNotOpposite : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [negY_of_short hg.hShortForm]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [negY_of_short hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨hxOneReduction.unique2 (by rw [hx]; exact hxTwoReduction), hyOneReduction.unique2 (by rw [hy]; exact hyTwoReduction.neg2)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some hNotOpposite]
    have hSlopeConst : IsPowerSeriesConst (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have hbEq15 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at hSphere
            linear_combination hSphere - hReductionAuxiliary
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have hTwoB : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← hbEq15, hb', neg_zero]
        rw [slope_of_short_doubling hg.hShortForm ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (hyOneReduction.unique2 (by rw [hy]; exact hyTwoReduction.neg2))
          rw [slope_of_short_doubling hg.short hx hy]
          exact ((hThreeConst.mul (hxOneReduction.pow 2)).add hg.hA4Reduction).div4 (r2.mul hyOneReduction) hTwoB
        · have hD : IsPowerSeriesConst (y₁ + y₂) (2 * b₁) := by
            have h' := hyOneReduction.add hyTwoReduction
            rw [← hbEq15] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.ne_zero4 hTwoB
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have hSumConst2 : IsPowerSeriesConst (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((hxOneReduction.pow 2).add (hxOneReduction.mul hxTwoReduction)).add (hxTwoReduction.pow 2)).add hg.hA4Reduction
            rw [← ha] at h'
            convert h' using 1
            ring
          exact hSumConst2.div4 hD hTwoB
      · have hx : x₁ ≠ x₂ := fun hx => ha (hxOneReduction.unique2 (by rw [hx]; exact hxTwoReduction))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (hyOneReduction.sub2 hyTwoReduction).div4 (hxOneReduction.sub2 hxTwoReduction) (sub_ne_zero.2 ha)
    apply reduce_point_of_reduced_coords
    · rw [addX_of_short hg.short, addX_of_short hg.hShortForm]
      exact ((hSlopeConst.pow 2).sub2 hxOneReduction).sub2 hxTwoReduction
    · rw [addY_of_short hg.short, addY_of_short hg.hShortForm]
      exact ((hSlopeConst.mul ((((hSlopeConst.pow 2).sub2 hxOneReduction).sub2 hxTwoReduction).sub2 hxOneReduction)).add hyOneReduction).neg2

private lemma reduce_add_of_left_x_pole (hg : ShortWeierstrassGoodReduction W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hTwoAux2 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ OrderAtLeast2 0 x₁) (hxTwoReduction : IsPowerSeriesConst x₂ a₂) (hyTwoReduction : IsPowerSeriesConst y₂ b₂) :
    reducePoint hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ hTwoAux2 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have r2 : IsPowerSeriesConst (2 : LaurentSeries K) 2 := by simpa using isPowerSeriesConst_natCast (K := K) 2
  have hThreeConst : IsPowerSeriesConst (3 : LaurentSeries K) 3 := by simpa using isPowerSeriesConst_natCast (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [OrderAtLeast2])
  obtain ⟨o, ho⟩ := exists_orderTop_eq hx0
  have hOrderNeg : o < 0 := by
    unfold OrderAtLeast2 at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have hxOneOrder : OrderAtLeast2 o x₁ := ho.ge
  have hxTwoOrder : OrderAtLeast2 o x₂ := hxTwoReduction.orderAtLeast_zero2.mono hOrderNeg.le
  have dA := hg.hA4Reduction.orderAtLeast_zero2
  have hOrdX := hg.hA6Reduction.orderAtLeast_zero2
  have hOrdY := hyTwoReduction.orderAtLeast_zero2
  have d2 := r2.orderAtLeast_zero2
  have d3 := hThreeConst.orderAtLeast_zero2
  obtain ⟨q, hq, hThreeOrder⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have hLinOrder : OrderAtLeast2 o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul hxOneOrder).mono (by omega)).add (hOrdX.mono hOrderNeg.le)
    have hCubeOrder : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine orderTop_eq_of_orderAtLeast ((show OrderAtLeast2 (3 * o) (x₁ ^ 3) from hCubeOrder.ge).add
        (hLinOrder.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, hLinOrder.coeff_eq_zero_of_lt (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne hCubeOrder
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := exists_orderTop_eq hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have hQLtO : q < o := by omega
  have hOrdY1 : OrderAtLeast2 q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ hxTwoReduction.orderAtLeast_zero2
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine orderTop_eq_of_orderAtLeast (hxOneOrder.sub2 hxTwoOrder) ?_
    rw [HahnSeries.coeff_sub, hxTwoReduction.orderAtLeast_zero2.coeff_eq_zero_of_lt hOrderNeg, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, invDiff⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have hOrdInv : OrderAtLeast2 (-o) i := by
    rw [invDiff]
    exact (orderTop_inv hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [invDiff]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply reduce_point_of_reduced_coords
  · rw [Affine.slope_of_X_ne hx, addX_of_short hg.short, div_eq_mul_inv, ← invDiff]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have hOrdExpr : OrderAtLeast2 q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul hxOneOrder).mono (by omega)).add (hOrdX.mono (by omega))).sub2
        (((d2.mul hOrdY1).mul hOrdY).mono (by omega))).add ((hyTwoReduction.pow 2).orderAtLeast_zero2.mono
          (by omega))).add (((d3.mul hxOneOrder).mul (hxTwoReduction.pow 2).orderAtLeast_zero2).mono (by omega))
        |>.sub2 ((r2.mul (hxTwoReduction.pow 3)).orderAtLeast_zero2.mono (by omega))
    simpa only [add_zero] using
      hxTwoReduction.add (isPowerSeriesConst_zero_of_orderAtLeast_one (((hOrdExpr.mul hOrdInv).mul hOrdInv).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, addY_of_short hg.short, div_eq_mul_inv, ← invDiff]
    have hNegY : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [hNegY]
    have hInvCubeOrder : OrderAtLeast2 (-o + -o + -o) (i * i * i) := (hOrdInv.mul hOrdInv).mul hOrdInv
    have hOrdTwoO : OrderAtLeast2 (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul hxOneOrder).mono (by omega)).add (hOrdX.mono (by omega))).add
        ((((d3.mul hxOneOrder).mul hxOneOrder).mul hxTwoReduction.orderAtLeast_zero2).mono (by omega))).sub2
          (((d3.mul hxOneOrder).mul (hxTwoReduction.pow 2).orderAtLeast_zero2).mono (by omega))).add
        ((hxTwoReduction.pow 3).orderAtLeast_zero2.mono (by omega))
    have hOrdO : OrderAtLeast2 o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul hxOneOrder).mono (by omega)).add (hOrdX.mono (by omega))).add
        ((hyTwoReduction.pow 2).orderAtLeast_zero2.mono (by omega))).add
          (((d3.mul hxOneOrder).mul (hxTwoReduction.pow 2).orderAtLeast_zero2).mono (by omega))).sub2
        ((r2.mul (hxTwoReduction.pow 3)).orderAtLeast_zero2.mono (by omega))
    have hOrdProd : OrderAtLeast2 (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((hOrdY1.sub2 (hOrdY.mono (by omega))).mul hOrdO).add
        (((d2.mul (hyTwoReduction.pow 2).orderAtLeast_zero2).mul hOrdY1).mono (by omega))
    have r₁ := isPowerSeriesConst_zero_of_orderAtLeast_one ((hOrdTwoO.mul hInvCubeOrder).mono (by omega))
    have r₂ := isPowerSeriesConst_zero_of_orderAtLeast_one ((hOrdProd.mul hInvCubeOrder).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (hyTwoReduction.add ((r2.mul hyTwoReduction).mul r₁)).sub2 r₂

private lemma reduce_add_of_right_integral (hg : ShortWeierstrassGoodReduction W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxTwoReduction : IsPowerSeriesConst x₂ a₂) (hyTwoReduction : IsPowerSeriesConst y₂ b₂) :
    reducePoint hg (P + .some x₂ y₂ h₂) = reducePoint hg P + reducePoint hg (.some x₂ y₂ h₂) := by
  have hTwoAux2 := hg.nonsingular_of_reduced_coords h₂.1 hxTwoReduction hyTwoReduction
  rw [reduce_point_of_reduced_coords hg h₂ hTwoAux2 hxTwoReduction hyTwoReduction]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change reducePoint hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact reduce_point_of_reduced_coords hg h₂ hTwoAux2 hxTwoReduction hyTwoReduction
  · by_cases hx : OrderAtLeast2 0 x₁
    · have hxOneReduction := isPowerSeriesConst_of_orderAtLeast_zero hx
      have hyOneReduction := isPowerSeriesConst_of_orderAtLeast_zero (hg.order_nonneg_y_of_x h₁.1 hx)
      have h₁₀ := hg.nonsingular_of_reduced_coords h₁.1 hxOneReduction hyOneReduction
      rw [reduce_point_of_reduced_coords hg h₁ h₁₀ hxOneReduction hyOneReduction]
      exact reduce_add_of_integral_coords hg h₁ h₂ h₁₀ hTwoAux2 hxOneReduction hyOneReduction hxTwoReduction hyTwoReduction
    · rw [reduce_point_of_x_pole hg h₁ hx, zero_add]
      exact reduce_add_of_left_x_pole hg h₁ h₂ hTwoAux2 hx hxTwoReduction hyTwoReduction

private lemma special_j_good_reduction (j₀ : ℤ) :
    ShortWeierstrassGoodReduction (specialJLaurentCurve K j₀) (specialJFamily j₀ (0 : K)) := by
  have hSingleConst : IsPowerSeriesConst (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have hNeg27Reduction : IsPowerSeriesConst (-27 : LaurentSeries K) (-27) := by
    simpa using (isPowerSeriesConst_natCast (K := K) 27).neg2
  have hNeg54Reduction : IsPowerSeriesConst (-54 : LaurentSeries K) (-54) := by
    simpa using (isPowerSeriesConst_natCast (K := K) 54).neg2
  by_cases h : j₀ = 1728
  · refine ⟨by simp [specialJLaurentCurve, specialJFamily, h], by simp [specialJFamily, h], ?_, ?_, ?_⟩ <;>
      simp only [specialJLaurentCurve, specialJFamily, h, ↓reduceIte]
    · exact hNeg27Reduction
    · exact hNeg54Reduction.mul hSingleConst
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have hX18 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using hX18
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [specialJLaurentCurve, specialJFamily, h], by simp [specialJFamily, h], ?_, ?_, ?_⟩ <;>
      simp only [specialJLaurentCurve, specialJFamily, h, ↓reduceIte]
    · exact hNeg27Reduction.mul hSingleConst
    · exact hNeg54Reduction
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem special_j_torsion_specialization : SpecialJTorsionSpecialization := by
  intro K _ _ j₀ p T x₁ hp hpOdd hT hx
  have := Fact.mk hp
  have hg := special_j_good_reduction (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have hConstX2 : IsPowerSeriesConst x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := isPowerSeriesConst_of_orderAtLeast_zero (hg.order_nonneg_y_of_x h.1 hConstX2.orderAtLeast_zero2)
  have hmul : ∀ k : ℕ, reducePoint hg (k • Affine.Point.some x y h) =
      k • reducePoint hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, reduce_add_of_right_integral hg _ h hConstX2 ry, ih]
  have hpT : p • reducePoint hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have hReduceNeZero : reducePoint hg (Affine.Point.some x y h) ≠ 0 := by
    rw [reduce_point_of_reduced_coords hg h (hg.nonsingular_of_reduced_coords h.1 hConstX2 ry) hConstX2 ry]
    exact Affine.Point.some_ne_zero _
  have hReduceOrder : addOrderOf (reducePoint hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT hReduceNeZero
  refine ⟨reducePoint hg (.some x y h), hReduceOrder, fun k hk2 hkp => ?_⟩
  have hk : k • reducePoint hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hReduceOrder] at hdvd
    exact absurd (Nat.le_of_dvd hk2 hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : OrderAtLeast2 0 u
  · obtain ⟨F, hF, hF0⟩ := isPowerSeriesConst_of_orderAtLeast_zero hu
    have hConstX := isPowerSeriesConst_of_orderAtLeast_zero hu
    have hConstY := isPowerSeriesConst_of_orderAtLeast_zero (hg.order_nonneg_y_of_x huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [reduce_point_of_reduced_coords hg huv (hg.nonsingular_of_reduced_coords huv.1 hConstX hConstY) hConstX hConstY]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (reduce_point_of_x_pole hg huv hu) hk

end ArithmeticResults
