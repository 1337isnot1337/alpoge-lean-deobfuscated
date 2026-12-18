/- Reading edition
Packages preliminary hypotheses and derives bounds for height sublevel sets, individual
points, subgroup counts, and linearly independent families of rational points.
Warning: the hypothesis fields `den`, `num`, `can` and `badLocus` are inputs, not a denominator, numerator, canonical height or bad locus. `exists_witness_above_cubic_threshold` proves a canonical height exists; no cubic threshold appears. `hasCompactSupport2` is an Ackermann bound function, not compact support.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
set_option autoImplicit false

namespace CanonicalHeights2.Poly
open Module

structure PreliminaryHeightHypotheses : Prop where
  base_witness_of_siegel_input : PeriodSetupExists
  is_galois_of_algebraic_alg_closed : TorsionPoints2.importedTwoVarietyStatement
  den : ThetaHeightBoundByFieldDegree
  leftInput4 : SmallPointCountByFieldDegree
  badLocus : BadReductionLogNormBound
  height_consequence_of_dual_frobenius : RegularFormBoundOfThetaHeight
  height_bound_of_neron_criteria : ImportedHeightBoundCriterion
  transfer_of_smul_mem_closure : GeneratesOfMultipleInClosure
  num : SmallPointNumericalBounds
  can : EmbeddingCanonicalHeightAgreement
  left_independent_input_proof : SmallPointGapAndCounting
  reg : GramDeterminantAndGenerationBounds

variable (o : PreliminaryHeightHypotheses)
include o

theorem sublevel_bound_of_hypotheses : heightBound_of_small_generators := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.base_witness_of_siegel_input K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have hPowMono := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have hBoundAck : hasCompactSupport2 A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [hasCompactSupport2, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hPowMono 3))
    (Nat.mul_le_mul_left _ hPowMono)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have hAckNonneg : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.badLocus K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hBoundAck) (by positivity))
  have F := o.height_consequence_of_dual_frobenius K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have hStepOne : a * t ≤ a * (a * t) := by nlinarith
  have hStepTwo : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have hALe : a ≤ a * (a * t) := by nlinarith
  exact (o.height_bound_of_neron_criteria K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem point_bound_of_sublevel_bound : ImportedLangSilverman := fun K _ A m c g P G => sublevel_bound_of_hypotheses o K A m c g _ <|
  o.transfer_of_smul_mem_closure K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.canonicalHeight8 P))) G

theorem exists_witness_above_cubic_threshold (K : Ground2) [NumberField K] (A) (m) (c : ImportedEmbedding (K := K) A m) : HasCanonicalHeight c.logHeight3 :=
  (o.base_witness_of_siegel_input K A m c).elim fun s => (o.can K A m c s).1

theorem height_gap_and_subgroup_count : HeightGapAndSubgroupCount := fun K _ A m c => by
  have q := (exists_witness_above_cubic_threshold o K A m c).2
  obtain ⟨u, v⟩ := o.left_independent_input_proof _ c.canonicalHeight8 _ q (o.leftInput4 o.is_galois_of_algebraic_alg_closed K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem independent_family_bounds : regulatorBounds := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.canonicalHeight8 _ r P (exists_witness_above_cubic_threshold o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (height_gap_and_subgroup_count o K A m c).1 l
  exact ⟨u, fun g G => (o.height_bound_of_neron_criteria K A _ _).1 b (sublevel_bound_of_hypotheses o K A m c g t
    (o.transfer_of_smul_mem_closure K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end CanonicalHeights2.Poly
