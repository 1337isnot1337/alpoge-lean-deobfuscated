/- Reading edition
Proves that an origin-preserving isometric embedding of a convex cone from a real inner
product space into a complete CAT(0) cone-metric space preserves cone addition, Gram inner
products, and nonnegative scaling.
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
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (hWitness : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ pairing2 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v hWitness
  have hn : ∀ u ∈ C, norm2 (f u) = ‖u‖ := fun u hu => by rw [norm2, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, pairing2 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [pairing2, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hWitness w hw
  have hb : norm2 (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [normOf_box_sq, hn v hWitness, hn w hw, hi v hWitness w hw, norm_add_sq_real]; ring
  refine ⟨eq_add_of_norm_le (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (normOf_nonneg _)) (le_of_eq ?_), hi v hWitness w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v hWitness, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_right2, hn _ (hC a v hWitness), hn v hWitness, hi _ (hC a v hWitness) v hWitness, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end MetricCone

end AuxiliaryTheory
