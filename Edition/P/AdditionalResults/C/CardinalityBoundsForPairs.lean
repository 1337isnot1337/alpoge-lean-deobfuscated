/- Reading edition
Shows that the bound predicate survives passing to cardinalities of squared and
fourth-power product types, and that C·B^k ≤ B^c with c = ⌈C⌉ + k whenever B ≥ 2.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
set_option autoImplicit false
namespace GrowthBounds
variable {j R g : ℕ}
theorem AbsLe.of_nat2 {x : ℝ} (h : |x| ≤ 65536) : AbsLe j R x := AbsLe.discriminant_estimates_le_bound h
theorem Le.card_prod_self_le (h : Le j R g) : Le (j + 2) R (Fintype.card (Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.card_prod_prod_le (h : Le j R g) : Le (j + 3) R (Fintype.card ((Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g) × (Siegel2.SymplecticIndex g × Siegel2.SymplecticIndex g))) := by
  rw [Fintype.card_prod]; exact h.card_prod_self_le.mul h.card_prod_self_le
theorem exists_pow_bound_const_mul (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end GrowthBounds
