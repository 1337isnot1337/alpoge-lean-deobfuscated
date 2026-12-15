/- Reading edition
Constructs numerator and denominator polynomials for twice the sum of translated
x-coordinates over a negation-stable finite set and proves compatibility with field maps.
-/

module
public import P.Consequences.A.AffinePointMapAddMonoidHomPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def pointX : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def pointY2 : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def pairedTranslationNumerator (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def translationSumDenominator (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (pointX T)) ^ 2

open Classical in
noncomputable def translationSumNumerator (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, pairedTranslationNumerator W (pointX T) (pointY2 T) * ∏ T' ∈ S.erase T, (X - C (pointX T')) ^ 2

open Classical in
private theorem paired_translation_numerator_eval {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (pointX (.some u v h + .some x₀ y₀ hT) + pointX (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (pairedTranslationNumerator W x₀ y₀).eval u := by
  have hNonzero : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [pointX, addX, slope_of_X_ne hx, negY, pairedTranslationNumerator, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem translation_denominator_eval_ne_zero (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ pointX T) :
    (translationSumDenominator S).eval u ≠ 0 := by
  simp only [translationSumDenominator, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem twice_translation_sum_mul_denominator (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ pointX T) :
    2 * (∑ T ∈ S, pointX (.some u v h + T)) * (translationSumDenominator S).eval u = (translationSumNumerator S).eval u := by
  have hsym : ∑ T ∈ S, pointX (.some u v h + -T) = ∑ T ∈ S, pointX (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have hNondeg : ∀ T ∈ S, (pointX (.some u v h + -T) + pointX (.some u v h + T)) *
      (u - pointX T) ^ 2 = (pairedTranslationNumerator W (pointX T) (pointY2 T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact paired_translation_numerator_eval h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [translationSumDenominator, translationSumNumerator, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - pointX T') ^ 2) hT, ← mul_assoc, hNondeg T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem translation_denominator_image (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, pointX (m T) = f (pointX T)) (S : Finset W.toAffine.Point) :
    translationSumDenominator (S.image m) = (translationSumDenominator S).map f := by
  simp only [translationSumDenominator, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem translation_numerator_image (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, pointX (m T) = f (pointX T))
    (hy : ∀ T, pointY2 (m T) = f (pointY2 T)) (S : Finset W.toAffine.Point) :
    translationSumNumerator (S.image m) = (translationSumNumerator S).map f := by
  subst hW
  simp only [translationSumNumerator, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, pairedTranslationNumerator, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end ArithmeticResults
