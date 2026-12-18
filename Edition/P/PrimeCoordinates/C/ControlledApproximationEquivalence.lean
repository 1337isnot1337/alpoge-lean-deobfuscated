/- Reading edition
Controlled approximation along Ξ is an equivalence relation preserved by nonnegative
scaling. Two points are equivalent exactly when their distance tends to zero after
adding tΞ to each as t → ∞. Their asymptotic distances to any third point then agree.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceAndCancellation

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ξ x y z : M.F}

theorem ControlledApprox.refl2 (Ξ x : M.F) : ControlledApprox Ξ x x := controlled_approx_of_translate_eq (t := 0) rfl
theorem ControlledApprox.symm (h : ControlledApprox Ξ x y) : ControlledApprox Ξ y x := (asymptotic_dist_comm Ξ y x).trans h
theorem ControlledApprox.trans (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ y z) : ControlledApprox Ξ x z :=
  le_antisymm ((asymptotic_dist_triangle Ξ x y z).trans (by rw [h, h', add_zero])) (asymptotic_dist_nonneg Ξ x z)
theorem ControlledApprox.smul (h : ControlledApprox Ξ x y) (c : ℝ≥0) : ControlledApprox Ξ (c • x) (c • y) := by rw [ControlledApprox, asymptotic_dist_smul, h, mul_zero]
theorem controlledApprox_iff_tendsto :
    ControlledApprox Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_dist_translates Ξ x y, tendsto_nhds_unique (tendsto_dist_translates Ξ x y)⟩
theorem ControlledApprox.asymptoticDist_congr_left (h : ControlledApprox Ξ x y) (z : M.F) : asymptoticDist Ξ x z = asymptoticDist Ξ y z :=
  le_antisymm ((asymptotic_dist_triangle Ξ x y z).trans (by rw [h, zero_add]))
    ((asymptotic_dist_triangle Ξ y x z).trans (by rw [h.symm, zero_add]))

end AuxiliaryTheory.PrimeCoordinates
