/- Reading edition
Studies order lower bounds at places of a function field, relating poles of an inverse to
zeros, clearing poles by powers, and computing the order of shifted functions and of fⁿ⁺¹
+ g.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem order_pow_ge_of_order_ge_one (hC : FunctionFieldInputs) (x : Place5 k F) {u : F} (h : x.OrderAtLeast3 1 u) (n : ℕ) : x.OrderAtLeast3 n (u ^ n) := by
  induction n with
  | zero => simpa using x.ordGe_zero_algebraMap hC.valZero 1
  | succ n ih => simpa [pow_succ] using x.bounded_mul67 hC.existence3 ih h

theorem not_upperTail_zero_inv_iff (hC : FunctionFieldInputs) (x : Place5 k F) {u : F} (hu : u ≠ 0) : ¬x.OrderAtLeast3 0 u⁻¹ ↔ x.OrderAtLeast3 1 u := by
  rw [x.upperTail_iff_of_ne_zero (inv_ne_zero hu), x.upperTail_iff_of_ne_zero hu, x.valuation_order_inv hC.existence3 hu]
  omega

theorem exists_pow_clearing_poles (hC : FunctionFieldInputs) {u a : F} (hu : u ≠ 0) (ha : ∀ x : Place5 k F, x.OrderAtLeast3 0 u⁻¹ → x.OrderAtLeast3 0 a) :
    ∃ n : ℕ, ∀ x : Place5 k F, x.OrderAtLeast3 0 u → x.OrderAtLeast3 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.finiteSupport2 k F a a0).toFinset.sup fun x => (-x.order3 a).toNat, fun x hx => ?_⟩
  by_cases h : x.OrderAtLeast3 0 a
  · simpa using x.bounded_mul67 hC.existence3 h (x.regular_pow3 hC hx _)
  · have h1 := Finset.le_sup (f := fun x : Place5 k F => (-x.order3 a).toNat)
      ((hC.finiteSupport2 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.bounded_mono232 ?_ (x.bounded_mul67 hC.existence3 (Or.inr le_rfl)
      (order_pow_ge_of_order_ge_one hC x ((not_upperTail_zero_inv_iff hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem order_sub_const_ge_one_iff (hC : FunctionFieldInputs) (x : Place5 k F) (f : F) (l : k) :
    x.OrderAtLeast3 1 (f - algebraMap k F l) ↔ x.OrderAtLeast3 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.sub_val_upperTail_one hC h.1⟩
  have h2 : x.OrderAtLeast3 0 f := by
    simpa using hC.dualSpan _ _ x 0 _ _ (x.bounded_mono232 (by norm_num) h1) (x.ordGe_zero_algebraMap hC.valZero l)
  have h3 := (x.val_eq_zero_iff hC (x.bounded_mono232 (by norm_num) h1)).2 h1
  rw [x.val_sub18 hC h2 (x.ordGe_zero_algebraMap hC.valZero l), x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem upperTail_zero_sub_const_iff (hC : FunctionFieldInputs) (x : Place5 k F) (f : F) (l : k) : x.OrderAtLeast3 0 (f - algebraMap k F l) ↔ x.OrderAtLeast3 0 f :=
  ⟨fun h => by simpa using hC.dualSpan _ _ x 0 _ _ h (x.ordGe_zero_algebraMap hC.valZero l),
    fun h => x.bounded_sub8 hC.existence3 hC.dualSpan h (x.ordGe_zero_algebraMap hC.valZero l)⟩

theorem upperTail_zero_pow_add_iff (hC : FunctionFieldInputs) (x : Place5 k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.OrderAtLeast3 0 f → x.OrderAtLeast3 0 g)
    (h2 : x.OrderAtLeast3 0 f⁻¹ → x.OrderAtLeast3 0 (g * f⁻¹ ^ n)) : x.OrderAtLeast3 0 (f ^ (n + 1) + g) ↔ x.OrderAtLeast3 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.dualSpan _ _ x 0 _ _ (x.regular_pow3 hC h _) (h1 h)⟩
  have h3 : x.OrderAtLeast3 0 f⁻¹ := x.bounded_mono232 (by norm_num) ((not_upperTail_zero_inv_iff hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.bounded_sub8 hC.existence3 hC.dualSpan (x.bounded_mul67 hC.existence3 h (x.regular_pow3 hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
