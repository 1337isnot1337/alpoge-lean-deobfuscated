/- Reading edition
Proves that vanishing asymptotic distance along a direction is reflexive, symmetric,
transitive, preserved by scaling, characterized by convergence of translated distances,
and preserves asymptotic distances to other points.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ξ x y z : M.F}

theorem ControlledApprox.refl2 (Ξ x : M.F) : ControlledApprox Ξ x x :=
  le_antisymm ((asymptotic_dist_le_dist Ξ x x).trans_eq (dist_self x)) (asymptotic_dist_nonneg Ξ x x)
theorem ControlledApprox.symm (h : ControlledApprox Ξ x y) : ControlledApprox Ξ y x := (asymptotic_dist_comm Ξ y x).trans h
theorem ControlledApprox.trans (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ y z) : ControlledApprox Ξ x z :=
  le_antisymm ((asymptotic_dist_triangle Ξ x y z).trans_eq (by rw [h, h', add_zero])) (asymptotic_dist_nonneg Ξ x z)
theorem ControlledApprox.smul (h : ControlledApprox Ξ x y) (c : ℝ≥0) : ControlledApprox Ξ (c • x) (c • y) := by
  unfold ControlledApprox at h ⊢
  rw [asymptotic_dist_smul, h, mul_zero]
theorem controlledApprox_iff_tendsto :
    ControlledApprox Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_dist_translates Ξ x y, fun h => tendsto_nhds_unique (tendsto_dist_translates Ξ x y) h⟩
theorem ControlledApprox.asymptotic_dist_eq_map_dist (h : ControlledApprox Ξ x y) (z : M.F) : asymptoticDist Ξ x z = asymptoticDist Ξ y z := by
  have h₁ := asymptotic_dist_triangle Ξ x y z
  have h₂ := asymptotic_dist_triangle Ξ y x z
  have h₃ : asymptoticDist Ξ y x = 0 := h.symm
  unfold ControlledApprox at h
  linarith

end AuxiliaryTheory.PrimeCoordinates
