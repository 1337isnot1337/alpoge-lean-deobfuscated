/- Reading edition
Defines upper, lower, and exact power-of-two bounds for natural numbers and derives
comparison and arithmetic rules for sums, products, powers, quotients, and logarithms.
-/

module

public import P.Auxiliary.S.SmallCircuitsForArithmeticChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Log2

def Upper (x n : ℕ) : Prop := x ≤ 2 ^ n
def Lower (x n : ℕ) : Prop := 2 ^ n ≤ x
def Exact2 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem Exact2.up (h : Exact2 x n) : Upper x n := le_of_eq h
theorem Exact2.lo (h : Exact2 x n) : Lower x n := ge_of_eq h

theorem le_of_pow_bounds (hx : Upper x n) (hy : Lower y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem lt_of_exponent_lt (hx : Upper x n) (hy : Lower y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem Upper.mono (hx : Upper x n) (h : n ≤ m) : Upper x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Lower.mono (hx : Lower x n) (h : m ≤ n) : Lower x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem Upper.of_le2 (hy : Upper y n) (h : x ≤ y) : Upper x n := h.trans hy
theorem Lower.of_le2 (hx : Lower x n) (h : x ≤ y) : Lower y n := hx.trans h

theorem Upper.topPath : Upper 0 0 := Nat.zero_le _
theorem Upper.one2 : Upper 1 0 := le_rfl
theorem Upper.eq_zero_of_zsmul_eq_zero : Upper 2 1 := le_rfl
theorem Upper.of_nat2 (n : ℕ) : Upper (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem Upper.two_pow (n : ℕ) : Upper (2 ^ n) n := le_rfl
theorem Upper.add (hx : Upper x n) (hy : Upper y m) : Upper (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold Upper at *
  omega
theorem Upper.mul (hx : Upper x n) (hy : Upper y m) : Upper (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem Upper.pow (hx : Upper x n) (k : ℕ) : Upper (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem Upper.isBetweenAt_of_affine (hx : Upper x n) (hy : Lower y m) : Upper (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem Upper.log_two_le (hx : Upper x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem Upper.size2 (hx : Upper x n) (hn : Upper (n + 1) m) : Upper (size2 x) (3 * m) :=
  (hn.of_le2 (Nat.succ_le_succ hx.log_two_le)).pow 3

theorem Lower.of_one_le (h : 1 ≤ x) : Lower x 0 := h
theorem Lower.scaled_adjoint_product_nonneg (h : Lower x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem Lower.two_pow (n : ℕ) : Lower (2 ^ n) n := le_rfl
theorem Lower.mul (hx : Lower x n) (hy : Lower y m) : Lower (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem Lower.pow (hx : Lower x n) (k : ℕ) : Lower (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem Lower.isBetweenAt_of_affine (hx : Lower x n) (hy : Upper y m) (h0 : 0 < y) (h : m ≤ n) : Lower (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem Lower.size2 (x : ℕ) : Lower (size2 x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_right (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem add_max_left (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem mul_max_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "solve_dependence_goals" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Exact2.up; assumption) | exact Upper.topPath | exact Upper.one2 | exact Upper.eq_zero_of_zsmul_eq_zero | exact Upper.of_nat2 _
  | apply Upper.add | apply Upper.mul | exact Upper.two_pow _ | apply Upper.pow | (apply Upper.isBetweenAt_of_affine; on_goal 2 => assumption))
macro "solve_bound_goals" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Exact2.lo; assumption) | apply Lower.mul | exact Lower.two_pow _ | apply Lower.pow)

end AuxiliaryTheory.SignedSumProduct.Log2
