/- Reading edition
Selects a minimal finitely generated submodule satisfying a property and proves elementary
inequalities in ordered groups with zero relating powers of a ratio, a uniformizer and a
bound.
-/

import Mathlib

set_option autoImplicit false
namespace UniformBounds2.UltralimitArgument
open Module

theorem exists_minimal_fg_submodule {k L : Type} [Field k] [AddCommGroup L] [Module k L] (P : Submodule k L → Prop) (h : ∃ M : Submodule k L, M.FG ∧ P M) :
    ∃ M : Submodule k L, M.FG ∧ P M ∧ ∀ M' < M, ¬ P M' := by
  classical
  have h' : ∃ n, ∃ M : Submodule k L, M.FG ∧ P M ∧ finrank k M = n := h.elim fun M a => ⟨_, M, a.1, a.2, rfl⟩
  obtain ⟨M, f, p, e⟩ := Nat.find_spec h'
  refine ⟨M, f, p, fun M' l p' => ?_⟩
  haveI : FiniteDimensional k M := Module.Finite.iff_fg.2 f
  haveI : FiniteDimensional k M' := Submodule.finiteDimensional_of_le l.le
  exact Nat.find_min h' (e ▸ Submodule.finrank_lt_finrank_of_lt l) ⟨M', Module.Finite.iff_fg.1 inferInstance, p', rfl⟩

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {g J β π γ : Γ} {s r a : ℕ}
theorem lt_pow_mul_pow_of_le (hIndexJ : J ≠ 0) (h : γ < β ^ s) (hg : g ≤ γ * J ^ (s * a)) : g < J ^ (s * a) * β ^ s := by
  rw [mul_comm (J ^ (s * a))]
  exact hg.trans_lt (mul_lt_mul_of_pos_right h (pow_pos (zero_lt_iff.2 hIndexJ) _))
theorem pow_lt_pow_of_le (hIndexJ : J ≠ 0) (hβ : β ≠ 0) (hπ : π < 1) (hs : 0 < s) (hg : g ≤ β ^ r * J ^ (r * a + 1)) : (g * J⁻¹ * π) ^ s < (J ^ (s * a) * β ^ s) ^ r := by
  have p := zero_lt_iff.2 hIndexJ
  have e : (J ^ (s * a) * β ^ s) ^ r = (β ^ r * J ^ (r * a)) ^ s := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm, mul_comm s r]
    congr 2
    ring
  rw [e]
  refine pow_lt_pow_left₀ ?_ zero_le' hs.ne'
  have h1 : g * J⁻¹ ≤ β ^ r * J ^ (r * a) := by rwa [mul_inv_le_iff₀ p, mul_assoc, ← pow_succ]
  exact (mul_le_mul' h1 le_rfl).trans_lt (mul_lt_of_lt_one_right (mul_pos (pow_pos (zero_lt_iff.2 hβ) _) (pow_pos p _)) hπ)
theorem div_lt_one_of_pow_lt (hIndexJ : J ≠ 0) (hβ : β ≠ 0) (h : (g * J⁻¹ * π) ^ s < J ^ (s * a) * β ^ s) : g * J⁻¹ * π / (J ^ a * β) < 1 := by
  rw [mul_comm s a, pow_mul, ← mul_pow] at h
  exact (div_lt_one₀ (mul_pos (pow_pos (zero_lt_iff.2 hIndexJ) _) (zero_lt_iff.2 hβ))).2 (lt_of_pow_lt_pow_left₀ s zero_le' h)
theorem hInitialBound4 (hIndexJ : J ≠ 0) (hβ : β ≠ 0) (hπ : π ≠ 0) (h : g * J⁻¹ * π / (J ^ a * β) ≤ π) : g ≤ β * J ^ (a + 1) := by
  have p := zero_lt_iff.2 hIndexJ
  rw [div_le_iff₀ (mul_pos (pow_pos p _) (zero_lt_iff.2 hβ)), mul_comm π, mul_le_mul_iff_left₀ (zero_lt_iff.2 hπ), mul_inv_le_iff₀ p] at h
  rwa [pow_succ, ← mul_assoc, mul_comm β]
end UniformBounds2.UltralimitArgument
