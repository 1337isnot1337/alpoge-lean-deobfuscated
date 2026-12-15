/- Reading edition
Constructs a locally finite C² partition of unity on the union of an arbitrary family of
open subsets of the complex plane.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ArithmeticCore.MilnorWood2.Order

theorem exists_projective_partition_of_unity : TwiceDifferentiablePartitionOfUnity := by
  intro ι O hO
  classical
  let U : Opens ℂ := ⟨⋃ i, O i, isOpen_iUnion hO⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i => (Subtype.val ⁻¹' O i : Set U)) (fun i => (hO i).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show (x : ℂ) ∈ ⋃ i, O i from x.2)
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨fun i t => if h : t ∈ U then f i ⟨t, h⟩ else 0, fun t ht => ?_⟩
  let x : U := ⟨t, ht⟩
  have hExtend : ∀ i (y : U), (fun t => if h : t ∈ U then f i ⟨t, h⟩ else 0) y = f i y := by
    intro i y
    simp [y.2]
  refine ⟨fun i => ?_, f.fintsupport x, fun i hi => ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : U => (fun t => if h : t ∈ U then
        f i ⟨t, h⟩ else 0) (y : ℂ)) x := by
      simp only [hExtend]
      exact (f i).contMDiff x
    have h2 := (contMDiffAt_subtype_iff (U := U) (x := x)
      (f := fun t => if h : t ∈ U then f i ⟨t, h⟩ else 0)).mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).of_le (by norm_cast)
  · have := hf i ((f.mem_fintsupport_iff x i).mp hi)
    exact this
  · have hx : ∀ᶠ w in 𝓝 t, w ∈ U := U.isOpen.mem_nhds ht
    rw [← map_nhds_subtype_coe_eq_nhds ht hx, eventually_map]
    filter_upwards [f.eventually_finsupport_subset x] with y hy
    simp only [hExtend]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← f.sum_eq_one (mem_univ y)]
      refine (finsum_eq_sum_of_support_subset _ fun i hi' => ?_).symm
      exact hy (by simpa [SmoothPartitionOfUnity.finsupport] using hi')
    · by_contra hNonzero
      exact hi (hy (by simpa [SmoothPartitionOfUnity.finsupport] using hNonzero))

end ArithmeticCore.MilnorWood2.Order
