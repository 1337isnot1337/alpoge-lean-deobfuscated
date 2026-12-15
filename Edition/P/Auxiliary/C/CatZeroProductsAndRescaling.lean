/- Reading edition
Shows that L² products of complete CAT(0) spaces and positively rescaled metric spaces
remain complete CAT(0), with interpolation computed coordinatewise in products and
unchanged under rescaling.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
import P.Auxiliary.G.GeodesicPointCharacterization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

private theorem piLp_dist_sq_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCATZeroSpace (X i)] :
    CompleteCATZeroSpace (PiLp 2 X) where
  exists_midpoint x y := ⟨WithLp.toLp 2 fun i => CompleteCATZeroSpace.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [piLp_dist_sq_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => CompleteCATZeroSpace.dist_mid_sq_le _ _ _⟩

def RescaledSpace (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (RescaledSpace c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [CompleteCATZeroSpace X] :
    CompleteCATZeroSpace (RescaledSpace c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := RescaledSpace c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  exists_midpoint x y := ⟨CompleteCATZeroSpace.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (CompleteCATZeroSpace.dist_mid_sq_le (X := X) x y z) (sq_nonneg c.1)]⟩

namespace CompleteCATZeroSpace

theorem geodesic_piLp_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCATZeroSpace (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (interp x y t).ofLp i = interp (x.ofLp i) (y.ofLp i) t := by
  rw [← GeodesicGeometry2.eq_geodesic_of_dist_sq_le (p := WithLp.toLp 2 fun j => interp (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [piLp_dist_sq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => dist_sq_interp_le _ _ _ ht]

theorem geodesic_rescaled (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : interp (X := RescaledSpace c X) x y t = interp (X := X) x y t :=
  (GeodesicGeometry2.eq_geodesic_of_dist_sq_le (X := RescaledSpace c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (dist_sq_interp_le (X := X) x y z ht) (sq_nonneg c.1)]).symm

end CompleteCATZeroSpace

end AuxiliaryTheory
