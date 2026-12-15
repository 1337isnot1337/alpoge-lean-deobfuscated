/- Reading edition
Collects valuation facts for places, showing leading values vanish exactly for higher
order elements, are nonzero at order zero, and behave multiplicatively under powers of a
subspace of pairs.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.Pair.ForwardStepProof

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsCurveFunctionField k F]
  [IsCurveFunctionField k F']

theorem val_zero2 (hL : FunctionFieldInputs) (P : Place5 k F) : P.val (0 : F) = 0 := by
  have h := P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (0 : k)
  rwa [map_zero] at h

theorem val_eq_zero_of_upperTail_one (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (h : P.OrderAtLeast3 1 a) :
    P.val a = 0 :=
  P.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul (by simpa using h)

theorem val_ne_zero_of_order_zero2 (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : a ≠ 0)
    (h : P.order3 a = 0) : P.val a ≠ 0 := by
  intro hNeg
  have h1 := P.sub_val_upperTail hL.valMul (Or.inr h.ge : P.OrderAtLeast3 0 a)
  rw [hNeg, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem upperTail_one_of_val_eq_zero (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : P.OrderAtLeast3 0 a)
    (h : P.val a = 0) : P.OrderAtLeast3 1 a := by
  simpa [h] using P.sub_val_upperTail hL.valMul ha

theorem val_smul_of_regular (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : P.OrderAtLeast3 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul
    (P.ordGe_zero_algebraMap hL.valZero c) ha, P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul]

theorem pow_preserves_val_relation (hL : FunctionFieldInputs) (U : Submodule k (F × F')) (x : Place5 k F) (y : Place5 k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.OrderAtLeast3 0 u.1 ∧ y.OrderAtLeast3 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.OrderAtLeast3 0 q.1 ∧ y.OrderAtLeast3 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hC := hL.valZero
  have hV := hL.valMul
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.ordGe_zero_algebraMap hC c, y.ordGe_zero_algebraMap hC c, ?_⟩
    rw [x.valuation_algebraMap_eq_one3 hM hA hC hV, y.valuation_algebraMap_eq_one3 hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨hDegree34, hMonic79, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.bounded_mul67 hM hDegree34 hu1, by simpa using y.bounded_mul67 hM hMonic79 hu2, ?_⟩
      rw [y.val_mul50 hM hA hC hV hMonic79 hu2, x.val_mul50 hM hA hC hV hDegree34 hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨hDegree34, hMonic79, hq3⟩ := hq
      obtain ⟨hr1, hSndMem, hSndEq⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ hDegree34 hr1, hA k F' y 0 _ _ hMonic79 hSndMem, ?_⟩
      rw [y.val_add16 hM hA hC hV hMonic79 hSndMem, x.val_add16 hM hA hC hV hDegree34 hr1, mul_add, mul_add, hq3, hSndEq]

end ArithmeticCore.ValuedFunctionFields.Pair.ForwardStepProof
