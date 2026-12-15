/- Reading edition
Centers a filtration by translating away its first moment, then proves translation
invariance and idempotence, and shows squared distance equals centered squared distance
plus squared moment difference, giving contraction bounds.
-/

module

public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone CompleteCATZeroSpace
variable {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1)
include hm

theorem degree_truncation (x : Filtration2 L) : x.center2.mean2 = 0 := by
  rw [Filtration2.center2, degree_translate, hm]; ring

theorem truncation_translate (x : Filtration2 L) (c : ℝ) : (x.translate2 c).center2 = x.center2 := by
  simp only [Filtration2.center2, translate2_translate2, degree_translate, hm]
  congr 1; ring

theorem truncation_idempotent (x : Filtration2 L) : x.center2.center2 = x.center2 := by
  show x.center2.translate2 (-x.center2.mean2) = x.center2
  rw [degree_truncation hm, neg_zero, translate_zero]

theorem truncation_const (c : ℝ) : (const c : Filtration2 L).center2 = 0 := by
  rw [Filtration2.center2, firstMoment_const, hm, ← zero_translate, translate2_translate2,
    show c + -(c * 1) = 0 by ring, translate_zero]

theorem inner_truncation (x y : Filtration2 L) : pairing2 x.center2 y.center2 = pairing2 x y - x.mean2 * y.mean2 := by
  simp only [Filtration2.center2, inner_translate_left, inner_translate_right, degree_translate, hm]
  ring

theorem normOf_truncation_sq (x : Filtration2 L) : norm2 x.center2 ^ 2 = norm2 x ^ 2 - x.mean2 ^ 2 := by
  rw [← inner_self, ← inner_self, inner_truncation hm]; ring

theorem dist_sq_eq_truncation_add_degree (x y : Filtration2 L) :
    dist x y ^ 2 = dist x.center2 y.center2 ^ 2 + (x.mean2 - y.mean2) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_truncation_sq hm, normOf_truncation_sq hm, inner_truncation hm]; ring

theorem dist_truncation_le (x y : Filtration2 L) : dist x.center2 y.center2 ≤ dist x y := by
  have := dist_sq_eq_truncation_add_degree hm x y
  nlinarith [dist_nonneg (x := x.center2) (y := y.center2), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.mean2 - y.mean2)]

theorem normOf_truncation_le_dist_const (x : Filtration2 L) (c : ℝ) : norm2 x.center2 ≤ dist x (const c) := by
  have h := dist_truncation_le hm x (const c)
  rw [truncation_const hm] at h
  exact h

theorem norm_truncation_le (x : Filtration2 L) : norm2 x.center2 ≤ norm2 x := by
  have h := normOf_truncation_le_dist_const hm x 0
  rw [← zero_translate, translate_zero] at h
  exact h

theorem dist_const_sq (x : Filtration2 L) (c : ℝ) :
    dist x (const c) ^ 2 = norm2 x.center2 ^ 2 + (x.mean2 - c) ^ 2 := by
  rw [dist_sq_eq_truncation_add_degree hm, truncation_const hm, firstMoment_const, hm, mul_one]
  rfl

theorem normOf_truncation_mid_sq_le (x y : Filtration2 L) :
    norm2 (mid x y).center2 ^ 2 ≤ (norm2 x.center2 ^ 2 + norm2 y.center2 ^ 2) / 2 - dist x.center2 y.center2 ^ 2 / 4 := by
  have h := dist_mid_sq_le x y (const ((x.mean2 + y.mean2) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), dist_const_sq hm, dist_const_sq hm,
    dist_const_sq hm, dist_sq_eq_truncation_add_degree hm x y] at h
  nlinarith [sq_nonneg ((mid x y).mean2 - (x.mean2 + y.mean2) / 2)]

end Filtration2
end AuxiliaryTheory
