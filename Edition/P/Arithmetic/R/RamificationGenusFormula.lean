/- Reading edition
Proves the degree and fiber-count bound relating the extension degree over a
transcendental generator to the genus and preimage place count, with equality once the
finite value set contains a threshold subset.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.F.FiberRamificationDivisorSum

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IntermediateField Module

open Classical in
theorem ramification_genus_formula (_h : HypCombinationSystem) : FiberCardinalityBoundWithEventualEquality := by
  intro K L _ _ _ _ _ _ x tr
  have := finite_dimensional_over_parameter tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, hd2⟩ := exists_derivation_apply_eq_one2 (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at hd2
  obtain ⟨C, hC⟩ := exists_derivation_divisor hd
  have deg := (hC.is_canonical_divisor hd).indexWeight.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have hDegree := FiberRamificationSum.sum_derivation_divisor_over_fiber tr hd hd2 hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [FiberRamificationSum.canonical_divisor_eq_order_sub_one hd hd2 tr hC]
    have := FiberRamificationSum.local_order_pos_of_le_one tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end ArithmeticCore.Pipeline
