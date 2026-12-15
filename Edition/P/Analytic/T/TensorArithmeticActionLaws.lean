/- Reading edition
Verifies the arithmetic action on pure tensors, scalars, products and powers of
automorphisms, including compatibility with composition on units.
-/

import Mathlib
import P.Analytic.T.TensorProductArithmeticNorm

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem arithmetic_action_tmul (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    act2 K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [act2, Algebra.TensorProduct.map_tmul]

theorem arithmetic_action_one2 (x : F ⊗[K] M) : act2 K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [arithmetic_action_tmul]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem arithmetic_action_mul2 (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    act2 K M F (τ * τ') x = act2 K M F τ (act2 K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [arithmetic_action_tmul, arithmetic_action_tmul, arithmetic_action_tmul, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem arithmetic_action_algebra_map (τ : M ≃ₐ[K] M) (c : F) :
    act2 K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (act2 K M F τ).commutes c

theorem arithmeticActionUnits_mul_apply (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    arithmeticActionUnits K M F (τ * τ') x = arithmeticActionUnits K M F τ (arithmeticActionUnits K M F τ' x) := by
  exact Units.ext (arithmetic_action_mul2 τ τ' (x : F ⊗[K] M))

theorem arithmetic_action_pow (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    act2 K M F (τ ^ i) x = (act2 K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, arithmetic_action_one2, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, arithmetic_action_mul2, ih, Function.iterate_succ_apply]

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
