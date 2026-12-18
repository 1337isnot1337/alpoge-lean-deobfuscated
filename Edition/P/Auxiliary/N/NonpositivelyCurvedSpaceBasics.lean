/- Reading edition
Defines geodesic interpolation interp via the CAT(0) squared-distance inequality,
geodesic convexity and concavity, nonempty closed convex sets, running means,
constant-speed rays, and busemannSlope as lim (d(γ 0, γ t)^2 - d(x, γ t)^2)/(2t).
-/

module

public import P.Auxiliary.C.CompleteCATZeroMidpointAxiom
import P.Auxiliary.C.CATZeroGeodesicsFromMidpoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem exists_cat0_interpolant (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  GeodesicGeometry.exists_geodesic_point x y t
def interp (x y : X) (t : ℝ) : X := (exists_cat0_interpolant x y t).choose
def mid (x y : X) : X := interp x y (1 / 2)
theorem dist_sq_interp_le (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (interp x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (exists_cat0_interpolant x y t).choose_spec ht z
def isGeodesicConvex (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, interp x y t ∈ K
def isGeodesicConcave (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (interp x y t)
structure NonemptyClosedConvexSet (K : Set X) : Prop where
  closed : IsClosed K
  convex : isGeodesicConvex K
  ne : K.Nonempty
def runningMean (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => interp (runningMean x n) (x (n + 1)) (1 / (n + 2))
def isConstSpeedGeodesic (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def busemannSlope (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end CompleteCATZeroSpace

end AuxiliaryTheory
