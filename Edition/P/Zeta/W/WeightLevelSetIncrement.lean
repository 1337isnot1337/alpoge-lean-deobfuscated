/- Reading edition
Describes how incrementing one band count changes weight level sets, changing only the
chosen embedding, interlacing neighbouring levels, by unit jumps on the band, whose points
lie within exponential scale bounds.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.LocalCoverBounds2
open ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem weightLevel_update_eq {F F' : DepthProfile L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.index7)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.weightLevelSet F' τ k μ = E.weightLevelSet F τ k μ + if k = F τ j₁ then (E.bandSet j₁).indicator 1 μ else 0 := by
  subst hF
  unfold ZeroDensityData2.weightLevelSet
  have hsum : (∑ j ∈ Finset.range E.index7, if j = j₁ then
      (if k = F τ j₁ then (E.bandSet j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.bandSet j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases hjLe2 : j = j₁
  · subst hjLe2
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne hjLe2, if_neg hjLe2, add_zero]

theorem weightLevel_update_other {F F' : DepthProfile L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.weightLevelSet F' τ' = E.weightLevelSet F τ' := by
  subst hF
  funext k μ
  unfold ZeroDensityData2.weightLevelSet
  rw [Function.update_of_ne h]

theorem weightLevel_update_interlace {F F' : DepthProfile L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.index7)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.weightLevelSet F τ k μ ≤ E.weightLevelSet F' τ k μ ∧ E.weightLevelSet F' τ (k + 1) μ ≤ E.weightLevelSet F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [weightLevel_update_eq E hj hF]
    exact le_self_add
  · subst hF
    unfold ZeroDensityData2.weightLevelSet
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases hjLe2 : j = j₁
    · subst hjLe2
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne hjLe2]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem weightLevel_update_diff_eq_one {F F' : DepthProfile L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.index7)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.weightLevelSet F' τ k μ : ℝ) - E.weightLevelSet F τ k μ ≠ 0) :
    μ ∈ E.bandSet j₁ ∧ (E.weightLevelSet F' τ k μ : ℝ) - E.weightLevelSet F τ k μ = 1 := by
  rw [weightLevel_update_eq E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.bandSet j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem mem_band_bounds {j : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j) :
    E.bandScale j ≤ μ ∧ μ ≤ E.bandScale j * Real.exp E.bandWidth := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold ZeroDensityData2.bandScale
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have hJMulNLeT : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right hJMulNLeT hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold ZeroDensityData2.bandScale ZeroDensityData2.bandWidth
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end ZetaTheory.LocalCoverBounds2

end
