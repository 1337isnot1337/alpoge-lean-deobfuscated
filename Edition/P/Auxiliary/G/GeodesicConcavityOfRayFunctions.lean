/- Reading edition
Shows certain ray approximation functions along curves in complete CAT(0) cone spaces are
geodesically concave, and deduces concavity of the limiting function for constant speed
geodesics.
-/

module

public import P.Auxiliary.B.BusemannSlopesOfGeodesicRays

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
  have hConvex := dist_sq_interp_le x y (γ s) ht
  have htNonneg : 0 ≤ t := ht.1
  have hOneSubTNonneg : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [rayPairingApprox]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (interp x y t)]
  nlinarith

theorem isConstSpeedGeodesic.geodesicConcave_limit (h : isConstSpeedGeodesic γ c) : isGeodesicConcave (busemannSlope γ) := by
  intro x y t ht
  have hl := ((h.tendsto_rayPairingApprox x).const_mul (1 - t)).add ((h.tendsto_rayPairingApprox y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.tendsto_rayPairingApprox (interp x y t))
    fun s => geodesicConcave_ray_approx γ s x y t ht

end CompleteCATZeroSpace
end AuxiliaryTheory
