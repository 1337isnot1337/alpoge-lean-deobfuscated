/- Reading edition
Proves that an origin-fixing isometry from a closed convex cone of an inner product space
into a CAT(0) cone metric space preserves addition, Gram pairings, and nonnegative scalar
multiplication.
-/

module

public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.C.CatZeroProductsAndRescaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricCone
theorem isometry_cone_preserves_ops {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    [MetricCone X]
    [CompleteCATZeroSpace X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C)
      (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E}
      (hWitness : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ pairing2 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v :=
  by
  have hZeroMemC : (0 : E) ∈ C := by simpa using hC 0 v hWitness
  have hn : ∀ u ∈ C, norm2 (f u) = ‖u‖ := fun u hu => by
    rw [norm2, ← h0, hf u hu 0 hZeroMemC, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, pairing2 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [pairing2, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hWitness w hw
  refine ⟨?_, hi v hWitness w hw, fun a => ?_⟩
  · have hs : norm2 (f v ⊞₂ f w) = norm2 (f (v + w)) := by
      have hb := normOf_box_sq (f v) (f w)
      rw [hn v hWitness, hn w hw, hi v hWitness w hw] at hb
      rw [hn _ hvw, ← sq_eq_sq₀ (normOf_nonneg _) (norm_nonneg _), hb, norm_add_sq_real]; ring
    refine eq_add_of_norm_le hs.ge (le_of_eq ?_)
    rw [hs, hn _ hvw, hi _ hvw v hWitness, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · have ha := hC a v hWitness
    have he := eq_add_of_norm_le (w := f ((a : ℝ) • v)) (x := a • f v) (y := 0) ?_ ?_
    · rwa [box_zero] at he
    · rw [box_zero, hn _ ha, normOf_smul, hn v hWitness, norm_smul, NNReal.norm_eq]
    · rw [box_zero, inner_zero_right2, add_zero, normOf_smul, inner_smul_right2, hi _ ha v hWitness, hn v hWitness,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
end MetricCone

end AuxiliaryTheory
