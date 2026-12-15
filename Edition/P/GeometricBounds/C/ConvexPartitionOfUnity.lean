/- Reading edition
Proves that a nonnegative compactly supported smooth function on an open set splits as a
finite sum of such functions, each supported inside a convex open subset.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace convex_support_decomposition

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold
open Hyperbolic2 (ComplexVec)

theorem exists_convex_support_decomposition (n : ℕ) (B : Set (ComplexVec n)) (τ : ComplexVec n → ℝ) (hB : IsOpen B)
    (hτ : IsNonnegativeTestFunction B τ) : ∃ (k : ℕ) (O : Fin k → Set (ComplexVec n)) (t : Fin k → ComplexVec n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ IsNonnegativeTestFunction (O i) (t i)) ∧ τ = ∑ i, t i := by
  obtain ⟨hs, hc, hsub, hnn⟩ := hτ
  have hr : ∀ x ∈ tsupport τ, ∃ r > 0, ball x r ⊆ B :=
    fun x hx => Metric.isOpen_iff.1 hB x (hsub hx)
  choose! r hr0 hRatio7 using hr
  obtain ⟨s, hsK, hcov⟩ := (hc : IsCompact (tsupport τ)).elim_nhds_subcover
    (fun x => ball x (r x)) (fun x hx => ball_mem_nhds x (hr0 x hx))
  let e := s.equivFin
  let c : Fin s.card → ComplexVec n := fun i => (e.symm i : ComplexVec n)
  have hcMem : ∀ i, c i ∈ tsupport τ := fun i => hsK _ (e.symm i).2
  let O : Fin s.card → Set (ComplexVec n) := fun i => ball (c i) (r (c i))
  have hcover : tsupport τ ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
    simpa [O, c] using hxy
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ComplexVec n)
    (isClosed_tsupport τ) O (fun i => isOpen_ball) hcover
  refine ⟨s.card, O, fun i x => f i x * τ x, fun i => ⟨isOpen_ball, convex_ball _ _,
    hRatio7 _ (hcMem i), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (contMDiff_iff_contDiff.1 (f i).contMDiff).mul hs
  · exact hc.mul_left
  · exact tsupport_mul_subset_left.trans (hf i)
  · exact fun x => mul_nonneg (f.nonneg i x) (hnn x)
  · funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ tsupport τ
    · have h1 := f.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · have h0 : τ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]

end convex_support_decomposition

theorem convex_support_decomposition : ConvexSupportDecomposition := by
  intro n B τ hB hτ
  exact ArithmeticCore.MilnorWood2.TensorValuationExtension.convex_support_decomposition.exists_convex_support_decomposition n B τ hB hτ

end ArithmeticCore.MilnorWood2.TensorValuationExtension
