/- Reading edition
Proves in a complete CAT(0) space that a point satisfying the squared-distance comparison
inequality against every test point coincides with the geodesic interpolation point at the
same parameter between the endpoints.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeodesicGeometry2
open CompleteCATZeroSpace

theorem eq_geodesic_of_dist_sq_le {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = interp x y t := by
  obtain ⟨h0, h1⟩ := ht
  have hx := h x
  have hy := h y
  simp only [dist_self, dist_comm y] at hx hy
  exact eq_geodesic_of_dist_le ⟨h0, h1⟩
    ((sq_le_sq₀ dist_nonneg (mul_nonneg h0 dist_nonneg)).1 (by linear_combination hx))
    ((sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).1 (by linear_combination hy))

end AuxiliaryTheory.GeodesicGeometry2
