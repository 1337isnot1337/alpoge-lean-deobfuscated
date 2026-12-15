/- Reading edition
Shows that when A generates the field up to algebraic extension, some multiple of its
logarithmic size minus that of any B is effective, via integrality bounds.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

namespace MainTheorem6

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : boundedSections F (c • logSize id A) ⊆ boundedSections F (c' • logSize id A) :=
  boundedSections.mono (nsmul_le_nsmul_left (logSize_nonneg id A) h)

theorem exists_mem_interpolated_nsmul_of_mem_adjoin {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ boundedSections F (c • logSize id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using boundedSections.logSize id ha⟩
  | algebraMap c => exact ⟨0, by simpa using boundedSections.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (boundedSubmodule F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (logSize id A) c c' ▸ boundedSections.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ boundedSections F (c • logSize id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => exists_mem_interpolated_nsmul_of_mem_adjoin A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v hv => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (logSize_nonneg id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v hv).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end MainTheorem6

open MainTheorem6 in
theorem nsmul_sub_effective : DominationStep := by
  intro F M _ _ _ A B hA
  simp only [Vojta, mem_setOf_eq, boundedSections.mem_sub_logSize_iff, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using boundedSections.one_mem4⟩
  | insert b B _ ih =>
    obtain ⟨c, f, hc2, hf, hB⟩ := ih
    obtain ⟨y, hyNeZero, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := exists_mem_interpolated_nsmul_of_mem_adjoin A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero hc2 fun e => hyNeZero (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨boundedSections.mul hf h3, boundedSections.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ boundedSections.mul (hB a ha) h3⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
