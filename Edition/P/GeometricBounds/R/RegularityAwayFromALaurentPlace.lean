/- Reading edition
Characterizes regularity away from a place by integrality over a polynomial subalgebra and
relates integrality after division by powers to Laurent order bounds.
-/

import P.GeometricBounds.V.ValuationCriteriaAndLaurentOrders

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem regularOff_iff_isIntegral (hy : IsRegularAwayFromCenter j y) (h : (j y).order < 0) (f : K) :
    IsRegularAwayFromCenter j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [is_integral_iff_mem_valuation_subrings]
  exact ⟨fun hf P hP hyMem45 => hf P hP ⟨y, hyMem45, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem isIntegral_div_pow_iff_order_le (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : IsRegularAwayFromCenter j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, order_map_mul j h0 (inv_ne_zero (pow_ne_zero m hy)), order_map_inv, order_map_pow]
      omega
  rw [is_integral_iff_mem_valuation_subrings, ← key]
  refine ⟨fun H => ?_, fun H P hP hyMem45 => ?_⟩
  · obtain ⟨P, hP⟩ := exists_valuationSubring_order_nonneg j
    refine (hP _).1 (H P (fun a => (hP _).2 (order_map_algebra_map_eq_zero3 j a).ge) ((hP _).2 ?_))
    rw [order_map_inv]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem hyMem45 m)
    · exact hp P hP (fun z hzMem31 => not_lt.1 fun h => hz ⟨z, hzMem31, h⟩) _ H

theorem order_nonpos_of_regular_off {g : ℕ} (hg : HasRiemannRochGenus k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : IsRegularAwayFromCenter j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := mem_base_of_mem_all_valuationSubrings hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z hzMem31 => not_lt.1 fun h => hz ⟨z, hzMem31, h⟩) _ (not_le.1 h).le
  exact h (order_map_algebra_map_eq_zero3 j a).le

theorem isIntegrallyClosed_regularOff (hr : ∀ z, z ∈ regularOff2 j ↔ ∃ f, IsRegularAwayFromCenter j f ∧ j f = z) (hy : IsRegularAwayFromCenter j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (regularOff2 j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* regularOff2 j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (regularOff2 j)
      fun f => (hr _).2 ⟨f, (regularOff_iff_isIntegral hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (regularOff_iff_isIntegral hy h _).1 hf⟩, Subtype.ext hz⟩

end ArithmeticCore.MilnorWood2.Field
