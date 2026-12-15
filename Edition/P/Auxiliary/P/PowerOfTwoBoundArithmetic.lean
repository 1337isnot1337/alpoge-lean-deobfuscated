/- Reading edition
Defines upper, lower and exact power-of-two bounds on natural numbers and proves closure
rules under addition, multiplication, powers, division, logarithms and exponent changes,
plus distributive identities for max.
-/

module
public import P.Auxiliary.C.CircuitIndicatorsForBinaryEncodings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Log2

def Upper (x n : ℕ) : Prop := x ≤ 2 ^ n
def Lower (x n : ℕ) : Prop := 2 ^ n ≤ x
def Exact2 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem Exact2.up (h : Exact2 x n) : Upper x n := by
  exact h.le
theorem Exact2.lo (h : Exact2 x n) : Lower x n := by
  exact h.ge

theorem le_of_bounds (hx : Upper x n) (hy : Lower y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem lt_of_exponent_lt (hx : Upper x n) (hy : Lower y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem Upper.mono (hx : Upper x n) (h : n ≤ m) : Upper x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Lower.mono (hx : Lower x n) (h : m ≤ n) : Lower x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem Upper.of_le2 (hy : Upper y n) (h : x ≤ y) : Upper x n := by
  exact h.trans hy
theorem Lower.of_le2 (hx : Lower x n) (h : x ≤ y) : Lower y n := by
  exact hx.trans h

theorem Upper.topPath : Upper 0 0 := by
  exact Nat.zero_le _
theorem Upper.one2 : Upper 1 0 := by
  exact le_rfl
theorem Upper.eq_zero_of_zsmul_eq_zero : Upper 2 1 := by
  exact le_rfl
theorem Upper.of_nat2 (n : ℕ) : Upper (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem Upper.two_pow (n : ℕ) : Upper (2 ^ n) n := by
  exact le_rfl
theorem Upper.add (hx : Upper x n) (hy : Upper y m) : Upper (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold Upper at *
  rw [pow_succ]
  omega
theorem Upper.mul (hx : Upper x n) (hy : Upper y m) : Upper (x * y) (n + m) := by
  rw [Upper, pow_add]
  exact Nat.mul_le_mul hx hy
theorem Upper.pow (hx : Upper x n) (k : ℕ) : Upper (x ^ k) (k * n) := by
  rw [Upper, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem Upper.isBetweenAt_of_affine (hx : Upper x n) (hy : Lower y m) : Upper (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [Upper]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem Upper.log_two_le (hx : Upper x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem Upper.size2 (hx : Upper x n) (hn : Upper (n + 1) m) : Upper (size2 x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.log_two_le).trans hn
  rw [Upper, AuxiliaryTheory.SignedSumProduct.size2, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem Lower.of_one_le (h : 1 ≤ x) : Lower x 0 := by
  exact h
theorem Lower.scaled_adjoint_product_nonneg (h : Lower x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem Lower.two_pow (n : ℕ) : Lower (2 ^ n) n := by
  exact le_rfl
theorem Lower.mul (hx : Lower x n) (hy : Lower y m) : Lower (x * y) (n + m) := by
  rw [Lower, pow_add]
  exact Nat.mul_le_mul hx hy
theorem Lower.pow (hx : Lower x n) (k : ℕ) : Lower (x ^ k) (k * n) := by
  rw [Lower, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem Lower.isBetweenAt_of_affine (hx : Lower x n) (hy : Upper y m) (h0 : 0 < y) (h : m ≤ n) : Lower (x / y) (n - m) := by
  rw [Lower, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem Lower.size2 (x : ℕ) : Lower (size2 x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add_right (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem add_max_left (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem mul_max_left (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "solve_dependence_goals" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Exact2.up; assumption) | exact Upper.topPath | exact Upper.one2 | exact Upper.eq_zero_of_zsmul_eq_zero | exact Upper.of_nat2 _
  | apply Upper.add | apply Upper.mul | exact Upper.two_pow _ | apply Upper.pow | (apply Upper.isBetweenAt_of_affine; on_goal 2 => assumption))
macro "solve_bound_goals" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Exact2.lo; assumption) | apply Lower.mul | exact Lower.two_pow _ | apply Lower.pow)

end AuxiliaryTheory.SignedSumProduct.Log2
