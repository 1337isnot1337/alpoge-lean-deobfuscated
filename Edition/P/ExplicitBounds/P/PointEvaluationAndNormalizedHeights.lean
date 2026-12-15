/- Reading edition
Proves arithmetic compatibility of point evaluation on its domain and establishes
normalized height inequalities for sums, products, inverses and rational constants.
-/

import P.ExplicitBounds.L.LogJacobianFramesAndLocalComparisons

section

noncomputable section
namespace ArithBounds.PeriodBounds
open _root_.NumberField Height Module StatementData MvPolynomial

namespace RationalPoint2
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_eq_map_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, hx]

theorem val_zero2 : z.val 0 = 0 :=
  (val_eq_map_of_mem z z.A.zero_mem).trans (map_zero z.φ)

theorem val_one2 : z.val 1 = 1 :=
  (val_eq_map_of_mem z z.A.one_mem).trans (map_one z.φ)

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [val_eq_map_of_mem z (add_mem hx hy), val_eq_map_of_mem z hx, val_eq_map_of_mem z hy, ← map_add]
  rfl

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [val_eq_map_of_mem z (mul_mem hx hy), val_eq_map_of_mem z hx, val_eq_map_of_mem z hy, ← map_mul]
  rfl

theorem val_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero2]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← mem_and_val_mul z hx hx', mul_inv_cancel₀ h0, val_one2]

theorem val_ne_zero_of_inv_mem {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := mem_and_val_mul z hy hy'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

theorem val_nat_cast2 (n : ℕ) : z.val (n : K) = n :=
  (val_eq_map_of_mem z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem val_int_cast (a : ℤ) : z.val (a : K) = a :=
  (val_eq_map_of_mem z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem val_rat_cast_of_mem [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := mem_and_val_mul z hr (natCast_mem z.A r.den)
  rw [e, val_int_cast, val_nat_cast2] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem mem_and_val_aeval {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, val_int_cast z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [mem_and_val_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [mem_and_val_mul z hp.1 (he i), hp.2]⟩

end RationalPoint2

section Height
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem ht_one : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem ht_add_le (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem ht_inv (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem ht_neg (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem ht_nat_cast_le2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [ht_zero]
  | succ n ih =>
    have h := ht_add_le (n : F) 1
    rw [ht_one] at h
    push_cast
    linarith

theorem ht_int_cast_le (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [ht_neg] using ht_nat_cast_le2 n

theorem height_rat_cast_le (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := ht_mul_le (r.num : F) (r.den : F)⁻¹
  rw [ht_inv, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := ht_int_cast_le (F := F) r.num
  have := ht_nat_cast_le2 (F := F) r.den
  linarith

theorem log_abs_discr_nonneg3 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem normalized_point_height_nonneg (P : Pair) (z : ArithmeticCore.V.RationalPoint2 P.K F) : 0 ≤ normalizedPointHeight P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end ArithBounds.PeriodBounds
