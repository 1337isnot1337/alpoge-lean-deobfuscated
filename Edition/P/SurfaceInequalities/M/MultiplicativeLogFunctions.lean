/- Reading edition
Defines functions turning nonzero products into sums, derives values at one, inverses,
quotients, powers and products, and shows logarithms of valuations and of normalized
leading coefficients are such functions.
-/

import P.SurfaceInequalities.P.PaddedRefinementLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def IsMultiplicativeLog {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace IsMultiplicativeLog

variable {F : Type} [Field F] {g : F → ℝ} (h : IsMultiplicativeLog g)
include h

theorem genericFiber_intersection : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem inv2 {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.genericFiber_intersection] at this
  linarith

theorem isBetweenAt_of_affine {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.inv2 ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.genericFiber_intersection]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem zpow2 {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.inv2 (pow_ne_zero n ha), h.pow ha]

theorem prod13 {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.genericFiber_intersection]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end IsMultiplicativeLog

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem is_multiplicative_log_valuation (w : Valuation F ℝ≥0) : IsMultiplicativeLog fun a => size2 (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact neg_log_mul ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : Place5 Ω F) (a : F) : ℝ := size2 (b (x.val (a / x.uniformizer5 ^ x.order3 a)))

theorem lead_of_order_zero (b : Valuation Ω ℝ≥0) {x : Place5 Ω F} {a : F} (h : x.order3 a = 0) :
    lead b x a = size2 (b (x.val a)) := by simp [lead, h]

variable [IsCurveFunctionField Ω F]

theorem divide_uniformizer_power_unit (hC : FunctionFieldInputs) (x : Place5 Ω F) {a : F} (ha : a ≠ 0) :
    a / x.uniformizer5 ^ x.order3 a ≠ 0 ∧ x.order3 (a / x.uniformizer5 ^ x.order3 a) = 0 ∧ x.val (a / x.uniformizer5 ^ x.order3 a) ≠ 0 := by
  have hp := x.uniformizer_ne_zero4 hC.valNeZero
  have h1 : a / x.uniformizer5 ^ x.order3 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.order3 (a / x.uniformizer5 ^ x.order3 a) = 0 := by
    rw [x.order_div9 hC.existence3 ha (zpow_ne_zero _ hp), x.order_zpow2 hC.existence3 hp, x.order_uniformizer hC.valNeZero]
    ring
  exact ⟨h1, h2, (x.val_ne_zero_iff2 hC h1 (Or.inr h2.ge)).2 h2⟩

theorem lead_is_multiplicative (hC : FunctionFieldInputs) (b : Valuation Ω ℝ≥0) (x : Place5 Ω F) : IsMultiplicativeLog (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := divide_uniformizer_power_unit hC x ha
  obtain ⟨-, h2', hValBound⟩ := divide_uniformizer_power_unit hC x ha'
  have hp := x.uniformizer_ne_zero4 hC.valNeZero
  unfold lead
  rw [hC.existence3 Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact neg_log_mul ((map_ne_zero b).2 h3) ((map_ne_zero b).2 hValBound)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
