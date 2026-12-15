/- Reading edition
Controls pole orders of derivatives at a place where the derivative of the local parameter
is regular. A pole of order m becomes at most m + 1, with a Wronskian-type bound for mixed
combinations.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts

open ArithmeticCore.ValuedFunctionFields

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem derivation_pow_mul_self (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem regular_of_regular_param (hL : FunctionFieldInputs) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ExtendsDerivation d a) (Q : Place5 k F) (hQ : Q.OrderAtLeast3 0 (a Q.uniformizer5)) {f : F} (hf : Q.OrderAtLeast3 0 f) :
    Q.OrderAtLeast3 0 (a f) := by
  have hz := Q.order_uniformizer hL.valNeZero
  have h1 := (hL.latticeFrame k F Q Q.uniformizer5 a d hz hl).1
  have hmem : a Q.uniformizer5 ∈ Q.R := (hL.hMemIff k F Q _).mpr hQ
  exact (hL.hMemIff k F Q _).mp (h1.mpr hmem f ((hL.hMemIff k F Q f).mpr hf))

theorem derivation_eq_mul_log_form (hL : FunctionFieldInputs) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ExtendsDerivation d a) (P : Place5 k F) (hP : P.OrderAtLeast3 0 (a P.uniformizer5)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.order3 f = -m) :
    ∃ r : F, P.OrderAtLeast3 0 r ∧ a f = f * (r - (m : F) * (a P.uniformizer5 / P.uniformizer5)) := by
  have hParamProp := P.order_uniformizer hL.valNeZero
  have hParamNe2 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hL.valNeZero
  have hParamPow : P.uniformizer5 ^ m ≠ 0 := pow_ne_zero m hParamNe2
  have hu0 : f * P.uniformizer5 ^ m ≠ 0 := mul_ne_zero hf hParamPow
  have hOrderZero : P.order3 (f * P.uniformizer5 ^ m) = 0 := by
    rw [hL.existence3 k F P _ _ hf hParamPow, P.order_pow18 hL.existence3 hParamNe2, hParamProp, hm]
    ring
  have hOrderLe : P.OrderAtLeast3 0 (f * P.uniformizer5 ^ m) := Or.inr hOrderZero.ge
  have hgi : P.OrderAtLeast3 0 (f * P.uniformizer5 ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_order_inv hL.existence3 hu0, hOrderZero, neg_zero]
  refine ⟨a (f * P.uniformizer5 ^ m) / (f * P.uniformizer5 ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.bounded_mul67 hL.existence3 (regular_of_regular_param hL hl P hP hOrderLe) hgi
    simpa using this
  · have hu : a (f * P.uniformizer5 ^ m) = f * a (P.uniformizer5 ^ m) + P.uniformizer5 ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hLogDeriv := derivation_pow_mul_self a P.uniformizer5 m
    have hDerivRatio : a (f * P.uniformizer5 ^ m) / (f * P.uniformizer5 ^ m) =
        (a f * P.uniformizer5 + f * ((m : F) * a P.uniformizer5)) / (f * P.uniformizer5) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf hParamNe2)]
      linear_combination (f * P.uniformizer5) * hu + f ^ 2 * hLogDeriv
    rw [hDerivRatio]
    field_simp
    ring

theorem order_deriv_ge_neg_pole_order_sub_one (hL : FunctionFieldInputs) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ExtendsDerivation d a) (P : Place5 k F) (hP : P.OrderAtLeast3 0 (a P.uniformizer5)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.order3 f = -m) : P.OrderAtLeast3 (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := derivation_eq_mul_log_form hL hl P hP hf hm
  have hParamNe2 : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hL.valNeZero
  have hf' : P.OrderAtLeast3 (-m) f := Or.inr hm.ge
  have hzi : P.OrderAtLeast3 (-1) P.uniformizer5⁻¹ := by
    refine Or.inr ?_
    rw [P.valuation_order_inv hL.existence3 hParamNe2, P.order_uniformizer hL.valNeZero]
  have hm' : P.OrderAtLeast3 0 (m : F) := by
    have := P.ordGe_zero_algebraMap hL.valZero (m : k)
    simpa using this
  have hl' : P.OrderAtLeast3 (-1) ((m : F) * (a P.uniformizer5 / P.uniformizer5)) := by
    rw [div_eq_mul_inv]
    have := P.bounded_mul67 hL.existence3 hm' (P.bounded_mul67 hL.existence3 hP hzi)
    simpa using this
  have hb : P.OrderAtLeast3 (-1) (r - (m : F) * (a P.uniformizer5 / P.uniformizer5)) :=
    P.bounded_sub8 hL.existence3 hL.dualSpan (P.bounded_mono232 (by norm_num) hr) hl'
  rw [he]
  have := P.bounded_mul67 hL.existence3 hf' hb
  simpa [sub_eq_add_neg] using this

theorem wronskian_order_bound (hL : FunctionFieldInputs) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : ExtendsDerivation d a) (P : Place5 k F) (hP : P.OrderAtLeast3 0 (a P.uniformizer5)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.order3 x = -m) (hyJoint : P.order3 y = -n) :
    P.OrderAtLeast3 (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := derivation_eq_mul_log_form hL hl P hP hx hxm
  obtain ⟨r2, hr2Spec, hr2Eq⟩ := derivation_eq_mul_log_form hL hl P hP hy hyJoint
  have hCombEq : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, hr2Eq]
    ring
  have hxy : P.OrderAtLeast3 (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.existence3 k F P _ _ hx hy, hxm, hyJoint]
    omega
  have hn' : P.OrderAtLeast3 0 (n : F) := by simpa using P.ordGe_zero_algebraMap hL.valZero (n : k)
  have hm' : P.OrderAtLeast3 0 (m : F) := by simpa using P.ordGe_zero_algebraMap hL.valZero (m : k)
  have hs : P.OrderAtLeast3 0 ((n : F) * r1 - (m : F) * r2) :=
    P.bounded_sub8 hL.existence3 hL.dualSpan (by simpa using P.bounded_mul67 hL.existence3 hn' hr1)
      (by simpa using P.bounded_mul67 hL.existence3 hm' hr2Spec)
  rw [hCombEq]
  simpa using P.bounded_mul67 hL.existence3 hxy hs

end ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts
