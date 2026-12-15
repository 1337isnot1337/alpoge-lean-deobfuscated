import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-! # Small integer kernel vectors by reduction modulo a different integer in each row -/

namespace SmallKernel
open Matrix

variable {α β : Type*} [Fintype α]

/-- The sum of the absolute values in row i. -/
def rowWeight (A : Matrix β α ℤ) (i : β) : ℕ := ∑ j, (A i j).natAbs

/-- On the box of radius K, the i-th linear form has size at most K times its row weight. -/
theorem row_bound (A : Matrix β α ℤ) (K : ℕ) (c : α → ℤ)
    (hc : ∀ j, |c j| ≤ (K : ℤ)) (i : β) :
    |(A *ᵥ c) i| ≤ ((K * rowWeight A i : ℕ) : ℤ) := by
  rw [mulVec_apply_eq_sum]
  calc
    _ ≤ ∑ j, |A i j * c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * (K : ℤ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
    _ = _ := by simp [rowWeight, ← Finset.sum_mul, mul_comm]

variable [Fintype β]

/-- If there are more points than residue vectors, a difference lies in the integer kernel. -/
theorem exists_kernel (A : Matrix β α ℤ) (K : ℕ)
    (room : ∏ i, (K * rowWeight A i + 1) < (K + 1) ^ Fintype.card α) :
    ∃ c : α → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ j, |c j| ≤ (K : ℤ) := by
  classical
  let point (x : α → Fin (K + 1)) : α → ℤ := fun j => (x j).val
  let residues (x : α → Fin (K + 1)) (i : β) : ZMod (K * rowWeight A i + 1) :=
    (A *ᵥ point x) i
  obtain ⟨x, y, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt residues (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
    simpa only [ZMod.card] using room)
  -- Coordinates of a difference of two points of [0,K] lie in [-K,K].
  have small : ∀ j, |point x j - point y j| ≤ (K : ℤ) := by
    intro j
    simp only [point, abs_le]
    omega
  refine ⟨point x - point y, sub_ne_zero.mpr ?_, ?_, small⟩
  · intro eq
    exact ne (funext fun j => Fin.ext (Int.ofNat_injective (congrFun eq j)))
  · funext i
    -- The row modulus divides this coordinate, yet exceeds its absolute value.
    have dvd : ((K * rowWeight A i + 1 : ℕ) : ℤ) ∣ (A *ᵥ (point x - point y)) i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, mulVec_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
      exact congrFun same i
    exact Int.eq_zero_of_abs_lt_dvd dvd
      ((row_bound A K _ small i).trans_lt (by simp))

/-- Two columns per row suffice when every row has weight at most K + 1. -/
theorem two_columns (A : Matrix β α ℤ) (K : ℕ) (pos : 0 < K)
    (rows : ∀ i, rowWeight A i ≤ K + 1)
    (dim : 2 * Fintype.card β ≤ Fintype.card α) (cols : 0 < Fintype.card α) :
    ∃ c : α → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ j, |c j| ≤ (K : ℤ) := by
  apply exists_kernel
  have row : K * (K + 1) + 1 < (K + 1) ^ 2 := by
    rw [sq, Nat.add_mul, one_mul]
    omega
  calc
    _ ≤ ∏ _i : β, (K * (K + 1) + 1) :=
      Finset.prod_le_prod
        (fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left K (rows i)) 1)
    _ = (K * (K + 1) + 1) ^ Fintype.card β := by simp
    _ < (K + 1) ^ Fintype.card α := by
      rcases Nat.eq_zero_or_pos (Fintype.card β) with h | h
      · rw [h, pow_zero]
        exact Nat.one_lt_pow cols.ne' (by omega)
      · refine (Nat.pow_lt_pow_left row h.ne').trans_le ?_
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (Nat.succ_pos _) dim

-- Project 01 · P.M69166 · w959073 · lines 10–51, with a refined coordinate bound.
theorem uniform (A : Matrix β α ℤ) (H : ℕ) (entries : ∀ i j, |A i j| ≤ H)
    (dim : 2 * Fintype.card β ≤ Fintype.card α) (cols : 0 < Fintype.card α) :
    ∃ c : α → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 ∧
      ∀ j, |c j| ≤ ((max 1 (Fintype.card α * H - 1) : ℕ) : ℤ) := by
  refine two_columns A _ (by omega) (fun i => ?_) dim cols
  have h : rowWeight A i ≤ Fintype.card α * H := by
    calc
      _ ≤ ∑ _j : α, H := by
        apply Finset.sum_le_sum
        intro j _
        have aux := entries i j
        rw [← Int.natCast_natAbs] at aux
        exact_mod_cast aux
      _ = _ := by simp
  omega

end SmallKernel
