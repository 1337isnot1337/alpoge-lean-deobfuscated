/- Reading edition
Transfers line and circle distance bounds from the complex plane to the Euclidean plane
using the isometry associated with the standard complex orthonormal basis.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Complex AuxiliaryLemmas

private theorem bounded_dist_isometry_iff {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : BoundedRationalDistance g (e p) (e q) ↔ BoundedRationalDistance g p q := by
  simp only [BoundedRationalDistance, e.dist_eq]

private theorem curve_bound_of_isometry_preimage {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : FivePointDistancePropagation n g b (e ⁻¹' S) (e ⁻¹' Γ)) : FivePointDistancePropagation n g b S Γ := by
  rintro u w ⟨hu, hDist27, hUSpec⟩ hw hWDist hwu z hz i
  have hbase : BoundedPointConfiguration g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using hDist27 i,
      fun i j ↦ by simpa [bounded_dist_isometry_iff] using (bounded_dist_isometry_iff e.symm).2 (hUSpec i j)⟩
  have hRangeProp : BoundedDistancesTo g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (bounded_dist_isometry_iff e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using hWDist j) hRangeProp (e.symm z) (by simpa using hz) i
  simpa using (bounded_dist_isometry_iff e.symm).1 key

theorem transfer_complex_curve_bounds : LineAndCirclePlaneTransfer := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsRationalDistanceSet S) :
      HasRationalComplexDistances (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have hPreimageEq : e ⁻¹' euclideanLine a b c = complexLine a b c := by
      ext z
      simp [euclideanLine, complexLine, e]
    exact curve_bound_of_isometry_preimage e (hPreimageEq ▸ hL g _ (hS hRS) a b c hab)
  · have hPreimageSphere : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact curve_bound_of_isometry_preimage e (hPreimageSphere ▸ hC g _ (hS hRS) (e.symm c) r hr)

end ArithmeticResults.HomogeneousMap
