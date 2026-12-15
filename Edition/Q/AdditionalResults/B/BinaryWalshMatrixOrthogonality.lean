/- Reading edition
Shows that binary Walsh matrix entries are symmetric multiplicative signs and proves
normalized orthogonality over fields where two is nonzero.
-/

module
public import Q.AdditionalResults.F.FiniteSummandDecompositionRules
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorRestrictions
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def signMatrix (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma walshMatrix_add_left (x x' y : BinaryVector n) : walshMatrix K n (x + x') y = walshMatrix K n x y * walshMatrix K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [walshMatrix, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma walshMatrix_comm (x y : BinaryVector n) : walshMatrix K n x y = walshMatrix K n y x := by simp only [walshMatrix, mul_comm]
lemma walshMatrix_add_right (x y y' : BinaryVector n) : walshMatrix K n x (y + y') = walshMatrix K n x y * walshMatrix K n x y' := by
  simp only [walshMatrix_comm x, walshMatrix_add_left]
lemma walshMatrix_eq_bool_sign (x y : BinaryVector n) : ∃ b, walshMatrix K n x y = signMatrix K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma walshMatrix_mul_self (x y : BinaryVector n) : walshMatrix K n x y * walshMatrix K n x y = 1 := by
  obtain ⟨b, h⟩ := walshMatrix_eq_bool_sign (K := K) x y; cases b <;> simp [h, signMatrix]
lemma walshMatrix_normalized_orthogonality (h2 : (2:K) ≠ 0) (x y : BinaryVector n) :
    ∑ t, (2 ^ n)⁻¹ * walshMatrix K n x t * walshMatrix K n t y = indicator2 (x = y) := by
  simp only [mul_assoc, ← mul_sum, walshMatrix_comm _ y]
  by_cases h : x = y
  · simp [h, walshMatrix_mul_self, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : walshMatrix K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [walshMatrix, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => walshMatrix K n (x + y) t
  simp only [Equiv.coe_addRight, walshMatrix_add_right, e, ← sum_mul] at this
  simp only [← walshMatrix_add_left, h, boolIndicator_false]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, walshMatrix K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end TensorRestrictions
