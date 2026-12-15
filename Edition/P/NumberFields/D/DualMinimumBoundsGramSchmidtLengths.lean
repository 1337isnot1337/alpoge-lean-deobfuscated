/- Reading edition
Shows that a lower bound on nonzero dual lattice vector lengths bounds every Gram–Schmidt
length of an HKZ basis by dρ.
-/

import P.NumberFields.R.ReducedGramSchmidtIntervalProduct
import P.NumberFields.D.DualVectorBoundFromGramSchmidtTail

namespace ArithmeticCore.NumberFields
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem gram_schmidt_le_of_dual_minimum : gramSchmidtDualMinimumBound := by
  intro E _ _ d b ρ hb hBound2 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have hIccEq : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have hBound := gram_schmidt_pow_le_interval_prod b hb hBound2 i j hij
  rw [hm, hIccEq] at hBound
  obtain ⟨y, hyMem, hy0, hyNorm, hyTail⟩ := exists_short_dual_vector_tail b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have hmPos : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hmPos.ne').mp key
  have h1 := hρ y hyMem hy0 hyNorm
  have hRhoPos : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have hmLeD : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end ArithmeticCore.NumberFields
