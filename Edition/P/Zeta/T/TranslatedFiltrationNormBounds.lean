/- Reading edition
Shows that an integer step filtration supported on [−R, R] has translated norm at most 2R.
Also shows the growth-rate sum weighted by 2ib − b² is nonnegative.
-/

module

public import P.Zeta.B.BlockFloorReparametrization

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem normFromZero_translate_le (hM : M.mass2 = 1) {z : M.F} {radius8 : ℕ} (hz : IsIntegerStep z radius8) :
    norm2 (z.translate2 radius8) ≤ ((2 * radius8 : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * radius8 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.translate2 radius8).step (-((2 * radius8 : ℕ) : ℝ)) = ⊤ := by
    rw [Filtration2.step_translate]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg radius8 : (0 : ℝ) ≤ radius8)]
  have h2 : ∀ a > ((2 * radius8 : ℕ) : ℝ), (z.translate2 radius8).step a = ⊥ := by
    intro a ha
    rw [Filtration2.step_translate, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((radius8 : ℤ) : ℝ) + 1 < a - radius8 + 1 := by push_cast at ha ⊢; linarith
    have hCeilGe : (radius8 : ℤ) + 1 ≤ ⌈a - (radius8 : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast hCeilGe
  have hsq := Filtration2.norm_sq_le_of_step_bounds h1 h2
  rw [FiniteRankModel.lattice_unitDim_eq, hM, mul_one] at hsq
  have hn : 0 ≤ norm2 (z.translate2 radius8) := dist_nonneg
  nlinarith

theorem growthWeightedSum_nonneg {radius8 b : ℕ} (B : ℕ → SaturatedFamily M) : 0 ≤ weightedGrowthSum radius8 b B := by
  unfold weightedGrowthSum
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).growthRate := by
    rw [← (B i).dim_eval_eq_growthRate (p := ((1 : K), (0 : K))) (by simp)]
    exact FiniteRankModel.dim_nonneg _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end ZetaTheory.Probabilistic.JetComparison
