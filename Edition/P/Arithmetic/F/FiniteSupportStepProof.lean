/- Reading edition
Proves the step that a nonzero function has only finitely many zeros and poles, treating
constant functions separately from nonconstant ones using order multiplicativity and
constant valuations.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem finite_support_step : FiniteSupportStep := by
  intro hB hM hC k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    convert Set.finite_empty
    ext P
    simp [hC k F P c hc]
  push_neg at hcst
  have hPoleFinite : ∀ b : F, (∀ c : k, b ≠ algebraMap k F c) → {P : Place5 k F | 0 < P.order3 b}.Finite := by
    intro b hb
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin k {b}) F + 1)
    have h1 := hB k F b S hb
    have h2 : (S.card : ℤ) ≤ ∑ P ∈ S, max 0 (P.order3 b) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro P hPMem
      have := hS hPMem
      simp only [Set.mem_setOf_eq] at this
      push_cast
      omega
    rw [hcard] at h2
    push_cast at h2
    omega
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have ha0 : a ≠ 0 := ha
  apply ((hPoleFinite a hcst).union (hPoleFinite a⁻¹ hinv)).subset
  intro P hP
  simp only [Set.mem_setOf_eq, Set.mem_union] at hP ⊢
  rw [P.valuation_order_inv hM ha0]
  omega

end ArithmeticCore.ValuedFunctionFields
