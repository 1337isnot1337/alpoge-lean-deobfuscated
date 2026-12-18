/- Reading edition
For unit mass, squared distance splits into squared distance after centering and squared
difference of first moments. This proves centering is 1-Lipschitz and yields a midpoint bound.
-/

module

public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone CompleteCATZeroSpace
variable {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1)
include hm

theorem firstMoment_centerByFirstMoment (x : Filtration2 L) : x.centerByFirstMoment.firstMoment = 0 := by rw [centerByFirstMoment, firstMoment_translate, hm]; ring

theorem centerByFirstMoment_translate (x : Filtration2 L) (c : ℝ) : (x.translate2 c).centerByFirstMoment = x.centerByFirstMoment := by
  rw [centerByFirstMoment, centerByFirstMoment, translate2_translate2, firstMoment_translate, hm]; congr 1; ring

theorem centerByFirstMoment_idempotent (x : Filtration2 L) : x.centerByFirstMoment.centerByFirstMoment = x.centerByFirstMoment := centerByFirstMoment_translate hm x _

theorem centerByFirstMoment_const (c : ℝ) : (const c : Filtration2 L).centerByFirstMoment = 0 := by
  rw [← zero_translate, centerByFirstMoment_translate hm, centerByFirstMoment, first_moment_eq_zero2, neg_zero, translate_zero]

theorem inner_centerByFirstMoment (x y : Filtration2 L) : pairing2 x.centerByFirstMoment y.centerByFirstMoment = pairing2 x y - x.firstMoment * y.firstMoment := by
  rw [show y.centerByFirstMoment = y.translate2 (-y.firstMoment) from rfl, inner_translate_right, firstMoment_centerByFirstMoment hm, centerByFirstMoment, inner_translate_left]; ring

theorem normOf_centerByFirstMoment_sq (x : Filtration2 L) : norm2 x.centerByFirstMoment ^ 2 = norm2 x ^ 2 - x.firstMoment ^ 2 := by
  rw [← inner_self, ← inner_self, inner_centerByFirstMoment hm, sq]

theorem dist_sq_eq_centerByFirstMoment_add_firstMoment (x y : Filtration2 L) : dist x y ^ 2 = dist x.centerByFirstMoment y.centerByFirstMoment ^ 2 + (x.firstMoment - y.firstMoment) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_centerByFirstMoment_sq hm, normOf_centerByFirstMoment_sq hm, inner_centerByFirstMoment hm]; ring

theorem dist_centerByFirstMoment_le (x y : Filtration2 L) : dist x.centerByFirstMoment y.centerByFirstMoment ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_centerByFirstMoment_add_firstMoment hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem normOf_centerByFirstMoment_le_dist_const (x : Filtration2 L) (c : ℝ) : norm2 x.centerByFirstMoment ≤ dist x (const c) := by
  have := dist_centerByFirstMoment_le hm x (const c)
  rwa [centerByFirstMoment_const hm] at this

theorem norm_centerByFirstMoment_le (x : Filtration2 L) : norm2 x.centerByFirstMoment ≤ norm2 x := normOf_centerByFirstMoment_le_dist_const hm x 0

theorem dist_const_sq (x : Filtration2 L) (c : ℝ) : dist x (const c) ^ 2 = norm2 x.centerByFirstMoment ^ 2 + (x.firstMoment - c) ^ 2 := by
  rw [dist_sq_eq_centerByFirstMoment_add_firstMoment hm, centerByFirstMoment_const hm, firstMoment_const, hm, mul_one, norm2]

theorem normOf_centerByFirstMoment_mid_sq_le (x y : Filtration2 L) :
    norm2 (mid x y).centerByFirstMoment ^ 2 ≤ (norm2 x.centerByFirstMoment ^ 2 + norm2 y.centerByFirstMoment ^ 2) / 2 - dist x.centerByFirstMoment y.centerByFirstMoment ^ 2 / 4 := by
  have cn := dist_sq_interp_le x y (const ((x.firstMoment + y.firstMoment) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_sq hm, dist_const_sq hm, dist_const_sq hm,
    dist_sq_eq_centerByFirstMoment_add_firstMoment hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((interp x y (1 / 2)).firstMoment - (x.firstMoment + y.firstMoment) / 2)]

end Filtration2
end AuxiliaryTheory
