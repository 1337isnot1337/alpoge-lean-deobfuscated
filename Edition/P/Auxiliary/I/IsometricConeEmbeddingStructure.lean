/- Reading edition
Shows that an isometric map f with f 0 = 0 from a convex cone C in a real inner
product space into a CompleteCATZeroSpace MetricCone preserves addition, pairing2 as
inner ℝ, and ℝ≥0-scaling using polarization and the norm criterion for cone addition.
-/

module

public import P.Auxiliary.M.MetricConeInnerProductsAndAddition
public import P.Auxiliary.C.CompleteCATZeroProductsAndRescaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricCone
theorem isometry_cone_preserves_ops {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [MetricCone X]
    [CompleteCATZeroSpace X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (hv : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ pairing2 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v hv
  have hn : ∀ u ∈ C, norm2 (f u) = ‖u‖ := fun u hu => by rw [norm2, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, pairing2 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [pairing2, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hv w hw
  have hb : norm2 (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [normOf_box_sq, hn v hv, hn w hw, hi v hv w hw, norm_add_sq_real]; ring
  refine ⟨eq_add_of_norm_le (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (normOf_nonneg _)) (le_of_eq ?_), hi v hv w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v hv, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, hn _ (hC a v hv), hn v hv, hi _ (hC a v hv) v hv, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end MetricCone

end AuxiliaryTheory
