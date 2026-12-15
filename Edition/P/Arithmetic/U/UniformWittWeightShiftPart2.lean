/- Reading edition
Computes the effect of adding a constant to every coordinate weight and derives the
shifted weight bound from two simultaneous support bounds.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestrictionPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace WeightShift
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem index_weight_add_const2 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + δ) a = indexWeight p τ a + δ * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end WeightShift

open AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem weight_at_most_shift_of_inf : WeightSpaceShift := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [mem_weightAtMost_iff] at h1 h2 ⊢
  intro a ha
  have e1 : indexWeight p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : indexWeight p τ a ≤ γ := h2 a ha
  rw [WeightShift.index_weight_add_const2]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end ArithmeticCore
