/- Reading edition
Computes the order of a derivative at a place in terms of the uniformizer, and identifies
the canonical divisor of dx as order of x minus its value, minus one.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.FiberRamificationSum
open coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem order_one8 (P : Place2 k F) : P.ord2 (1 : F) = 0 := by simpa using P.order_algebraMap 1

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem order_neg5 (P : Place2 k F) (z : F) : P.ord2 (-z) = P.ord2 z := by simp [Place2.ord2, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem order_pow7 (P : Place2 k F) (z : F) (n : ℕ) : P.ord2 (z ^ n) = n * P.ord2 z := by
  rw [← zpow_natCast, P.order_zpow2]

theorem order_derivation_eq {d : Derivation k F F} (hd : d ≠ 0) (P : Place2 k F) {y : F} (hXNeZero7 : y ≠ 0) (hy : P.1 y < 1) :
    P.ord2 (d y) = P.ord2 y - 1 + P.ord2 (d P.u) := by
  obtain ⟨-, huProp, u0⟩ := P.uniformizer_spec
  have e1 : 0 < P.ord2 y := (P.order_pos_iff_valuation_lt_one hXNeZero7).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.ord2 y = n + 1 := ⟨(P.ord2 y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.ord2 (P.u ^ (n + 1)) = n + 1 := by rw [order_pow7, huProp]; push_cast; ring
  have hQuotNeZero : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero hXNeZero7 un
  have hJointZero : P.ord2 (y / P.u ^ (n + 1)) = 0 := by
    have := P.order_mul3 hQuotNeZero un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have hValOne : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.v_eq_sum_V hQuotNeZero, hJointZero]; simp
  have h := val_deriv_unit_mul_uniformizer_pow hd P hValOne (n := n)
  rw [div_mul_cancel₀ y un] at h
  have hduNeZero : d P.u ≠ 0 := (deriv_uniformizer_ne_zero_and_val_eq hd P huProp).1
  have e : P.ord2 (d y) = P.ord2 (P.u ^ n * d P.u) := by
    simp only [Place2.ord2, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.order_mul3 (pow_ne_zero _ u0) hduNeZero, order_pow7, huProp, hn]
  ring

def orderAtValue (x : F) (P : Place2 k F) : ℤ := P.ord2 (x - algebraMap k F (P.ev x))

theorem canonical_divisor_eq_order_sub_one {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : Divisor3 k F} (hC : IsDerivationDivisor d C) (P : Place2 k F) : C P = orderAtValue x P - 1 := by
  rw [hC P, orderAtValue]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hXNeZero7 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have hDerivEq30 : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := order_derivation_eq hd P hXNeZero7 (P.valuation_sub_ev_lt_one h)
    rw [hDerivEq30, order_one8] at this
    linarith
  · rw [P.ev_eq_zero_of_one_lt h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have hXNeZero7 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have hInvVal : P.ord2 x⁻¹ = - P.ord2 x := by rw [← zpow_neg_one, P.order_zpow2]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have hDerivEq30 : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := order_derivation_eq hd P hXNeZero7 hy
    rw [hDerivEq30, order_neg5, order_pow7, hInvVal] at this
    push_cast at this
    linarith

end ArithmeticCore.Pipeline.FiberRamificationSum
