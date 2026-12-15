/- Reading edition
Packages the arithmetic size conditions needed for an iteration and shows an exponential
choice of width satisfies them once the exponent constant is large enough. Also proves an
exponent splitting bound.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure DecodeSizeBounds (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  activeBoolBitCount : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma pow_le_two_pow_mul (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma power_of_two_bounds {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    DecodeSizeBounds c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have hTwoPowILeZPowOne : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact two_pow_mono (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (pow_le_two_pow_mul c I).trans (by rw [pow_one, hz]; exact two_pow_mono (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (two_pow_mono hI).trans hTwoPowILeZPowOne
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have hTwoDLeZPowSucc : d * 2 ≤ z ^ (d + 1) := mul_le_pow_add (self_le_pow_self d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact two_pow_mono (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ hTwoPowILeZPowOne,
    top (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (self_le_pow_self c) (Nat.lt_two_pow_self.le.trans hTwoPowILeZPowOne)) hTwoDLeZPowSucc) z.pow_one.ge),
    top (mul_le_pow_add (mul_le_pow_add (mul_le_pow_add hc1 (self_le_pow_self c)) hTwoDLeZPowSucc) (add_le_pow_add_succ z.pow_one.ge le_rfl)),
    top (mul_le_pow_add (mul_le_pow_add (self_le_pow_self c) hTwoPowILeZPowOne) z.pow_one.ge), top (mul_le_pow_add (mul_le_pow_add (self_le_pow_self d) hTwoDLeZPowSucc) z.pow_one.ge),
    top (add_le_pow_add_succ (add_le_pow_add_succ (add_le_pow_add_succ (mul_le_pow_add hc1 (add_le_pow_add_succ z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (mul_le_pow_add (self_le_pow_self d) (mul_le_pow_add h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (pow_le_two_pow_mul c I) (by have := two_pow_mono hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact two_pow_mono (by nlinarith)

lemma width_params_exist {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (two_pow_mono (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (pow_le_two_pow_mul c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
