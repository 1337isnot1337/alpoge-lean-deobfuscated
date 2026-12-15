/- Reading edition
Proves a coefficient recursion for derivations on Laurent expansions by constructing, for
each index j, a finitely supported coefficient sequence starting with wʲ·u′ and vanishing
beyond j.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem derivation_coeff_recursion : ScaledDerivationStep := by
  intro k F _ _ _ D w u u' i s hs
  have key : ∀ j : ℕ, ∃ c : ℕ → F, c j = w ^ j * u' ∧ (∀ m, j < m → c m = 0) ∧
      ∀ q, (w • D)^[j] (u' * q) = ∑ m ∈ Finset.range (j + 1), c m * D^[m] q := by
    intro j
    induction j with
    | zero => exact ⟨fun m => if m = 0 then u' else 0, by simp, fun m hm => by simp [hm.ne'], by simp⟩
    | succ j ih =>
      obtain ⟨c, h₁, h₂, h₃⟩ := ih
      refine ⟨fun m => w * D (c m) + if m = 0 then 0 else w * c (m - 1), ?_, fun m hm => ?_, fun q => ?_⟩
      · simp [h₁, h₂ (j + 1), pow_succ', mul_assoc]
      · simp [h₂ m (by omega), h₂ (m - 1) (by omega)]
      · rw [Function.iterate_succ_apply', h₃, map_sum]
        simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ' _ (j + 1), h₂ (j + 1) (by omega)]
        simp only [map_zero, mul_zero, zero_mul, add_zero, if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
          ← Finset.sum_add_distrib, Function.iterate_succ_apply']
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Derivation.leibniz, Derivation.smul_apply, smul_eq_mul]
        ring
  have form : ∀ j : ℕ, ∃ c : ℕ → F, c j = w ^ j * u' ∧
      ∀ s, jetMap (w • D) j (u ⊗ₜ[k] u' * s) = u * ∑ m ∈ Finset.range (j + 1), c m * jetMap D m s := by
    intro j
    obtain ⟨c, h₁, -, h₃⟩ := key j
    refine ⟨c, h₁, fun s => box_induction_on (p := fun s => jetMap (w • D) j (u ⊗ₜ[k] u' * s) =
      u * ∑ m ∈ Finset.range (j + 1), c m * jetMap D m s) (fun f _ q _ => ?_) (fun s t hs ht => ?_) (mem_box_top s)⟩
    · rw [Algebra.TensorProduct.tmul_mul_tmul, castIntegralMatrix_tmul, h₃, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [castIntegralMatrix_tmul]
      ring
    · simp only [mul_add, map_add, hs, ht, Finset.sum_add_distrib]
  refine ⟨mem_jet_filtration_iff.2 fun j hj => ?_, ?_⟩
  · obtain ⟨c, -, h⟩ := form j
    rw [h, Finset.sum_eq_zero fun m hm => ?_, mul_zero]
    rw [mem_jet_filtration_iff.1 hs m (by have := Finset.mem_range.1 hm; omega), mul_zero]
  · obtain ⟨c, h₁, h⟩ := form i
    rw [h, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => ?_, h₁]
    · ring
    · rw [mem_jet_filtration_iff.1 hs m (Finset.mem_range.1 hm), mul_zero]

end ArithmeticCore.ValuedFunctionFields.riemannRoch
