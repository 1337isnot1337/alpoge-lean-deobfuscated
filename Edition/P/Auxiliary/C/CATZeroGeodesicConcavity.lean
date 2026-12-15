/- Reading edition
Uses the CAT(0) convexity inequality to prove geodesic concavity for a parameterized
family of functions along a curve, then passes to the limit to show geodesic concavity of
the limiting function.
-/

module

public import P.Auxiliary.G.GeodesicRayDistanceLimits

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [CompleteCATZeroSpace X]

theorem geodesicConcave_ray_approx (γ : ℝ≥0 → X) (s : ℝ≥0) : isGeodesicConcave fun n => rayPairingApprox γ n s := by
  intro x y t ht
  have cn := dist_sq_interp_le x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [rayPairingApprox, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem isConstSpeedGeodesic.geodesicConcave_limit (h : isConstSpeedGeodesic γ c) : isGeodesicConcave (busemannSlope γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_rayPairingApprox x).const_mul _).add ((h.tendsto_rayPairingApprox y).const_mul _))
    (h.tendsto_rayPairingApprox _) fun s => geodesicConcave_ray_approx γ s x y t ht

end CompleteCATZeroSpace
end AuxiliaryTheory
