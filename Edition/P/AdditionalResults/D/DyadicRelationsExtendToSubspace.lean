/- Reading edition
Combines decreasing subspaces of linear relations at dyadic scales with a vanishing
principle to obtain one nontrivial relation among the functions holding on the whole least
rational subspace.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements

set_option autoImplicit false
namespace ThetaMatrixArithmetic

private def relationSubspace2 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • augmentedCoords ω + augmentedCoords a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j a ha,
      hζ j a ha, add_zero]
  zero_mem' := by
    intro j a ha
    simp
  smul_mem' := by
    intro c ξ hξ j a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hξ j a ha, mul_zero]

private lemma relationSubspace_antitone_step {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    relationSubspace2 r f L ω (n + 1) ≤ relationSubspace2 r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have hDyadicEq : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hDyadicEq] at h
  exact h

theorem reduction13 : FirstAuxIndex → hFamilyBound2 → DiagonalAbsoluteValueEstimates := by
  intro hA1 hASecond ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := relationSubspace2 r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (relationSubspace_antitone_step r f L ω)
  have hVNeBot : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, hXiNe2, hXiNe⟩ := hξ n
    have hmem : ξ ∈ V n := hXiNe
    rw [h, Submodule.mem_bot] at hmem
    exact hXiNe2 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have hVMono : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, hXiNeZero2, hXiNe2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hVNeBot n₀)
  obtain ⟨W', hW', hWSpec⟩ := hASecond ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => hVMono n hXiNeZero2 j a ha)
  exact ⟨ξ, hXiNe2, fun x hx => hWSpec x (hW.2 hW' hx)⟩

end ThetaMatrixArithmetic
