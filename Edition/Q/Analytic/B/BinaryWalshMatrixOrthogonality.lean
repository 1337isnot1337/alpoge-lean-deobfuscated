/- Reading edition
Proves symmetry and multiplicativity of binary Walsh matrix entries and establishes
normalized orthogonality over fields where two is nonzero.
-/

module
public import Q.Analytic.F.FiniteSumDecompositionRules
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorRestrictions
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def boolSign (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma walshMatrix_add_left (x x' y : BinaryVector n) : walshMatrix K n (x + x') y = walshMatrix K n x y * walshMatrix K n x' y := by
  simp only [walshMatrix, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma walshMatrix_comm (x y : BinaryVector n) : walshMatrix K n x y = walshMatrix K n y x := by
  simp only [walshMatrix, mul_comm]
lemma walshMatrix_add_right (x y y' : BinaryVector n) : walshMatrix K n x (y + y') = walshMatrix K n x y * walshMatrix K n x y' := by
  rw [walshMatrix_comm, walshMatrix_add_left, walshMatrix_comm y, walshMatrix_comm y']
lemma walshMatrix_eq_bool_sign (x y : BinaryVector n) : ∃ b, walshMatrix K n x y = boolSign K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma walshMatrix_mul_self (x y : BinaryVector n) : walshMatrix K n x y * walshMatrix K n x y = 1 := by
  simp only [walshMatrix, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma walshMatrix_normalized_orthogonality (h2 : (2:K) ≠ 0) (x y : BinaryVector n) :
    ∑ t, (2 ^ n)⁻¹ * walshMatrix K n x t * walshMatrix K n t y = indicator2 (x = y) := by
  simp only [mul_assoc, walshMatrix_comm _ y, ← walshMatrix_add_left, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [walshMatrix_add_left, walshMatrix_mul_self, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : walshMatrix K n (x + y) (Pi.single i 1) = -1 := by
    simp [walshMatrix, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : BinaryVector n)) (walshMatrix K n (x + y))
  simp only [Equiv.coe_addRight, walshMatrix_add_right, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, walshMatrix K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, indicator2, hxy]

end TensorRestrictions
