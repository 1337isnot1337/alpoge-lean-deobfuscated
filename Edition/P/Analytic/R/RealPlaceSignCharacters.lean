/- Reading edition
Shows the product of signs at chosen real places is multiplicative on nonzero elements,
squares to one, has norm one, and is identically one for the empty set of places.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma complexSign_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    complexSign (a * b) = complexSign a * complexSign b := by
  unfold complexSign
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma complexSign_mul_self (r : ℝ) : complexSign r * complexSign r = 1 := by
  unfold complexSign
  split_ifs <;> norm_num

private lemma norm_complexSign (r : ℝ) : ‖complexSign r‖ = 1 := by
  unfold complexSign
  split_ifs <;> simp

theorem realPlaceSignProduct_mul (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : realPlaceSignProduct A (x * y) = realPlaceSignProduct A x * realPlaceSignProduct A y := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact complexSign_mul _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem realPlaceSignProduct_mul_self (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => complexSign_mul_self _

theorem norm_realPlaceSignProduct (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖realPlaceSignProduct A x‖ = 1 := by
  unfold realPlaceSignProduct
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_complexSign _

theorem realPlaceSignProduct_empty (x : K) : realPlaceSignProduct (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [realPlaceSignProduct]

end HeckeAnalysis

end Deduction2
