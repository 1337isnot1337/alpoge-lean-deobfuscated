/- Reading edition
Rewrites step integrals of grid-bounded filtrations and their convolutions as finite
lattice-convolution sums and proves an almost-superadditive lower bound with a logarithmic
error term.
-/

module
public import P.Auxiliary.G.GridBoundedFiltrationsAndDiscreteConvolution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

theorem integral_step_eq_grid_sum {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : Filtration2 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : GridBounded y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, hCoeffDecomp⟩ := AuxiliaryTheory.GridBounded.sample_bounds_and_top hδ my (le_refl ⌊R / δ⌋₊)
  have hStepEq10 : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (AuxiliaryTheory.GridBounded.step_decomposition my a)
  rw [hStepEq10]
  refine AuxiliaryTheory.integral_ceil_div_eq_sum hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hCoeffDecomp]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem integral_conv_eq_grid_sum {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : Filtration2 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : GridBounded y δ R) (hZBounded : GridBounded z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (AuxiliaryTheory.LatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, hCoeffDecomp⟩ := AuxiliaryTheory.GridBounded.sample_bounds_and_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨hDataZ, hCountEq⟩ := AuxiliaryTheory.GridBounded.sample_bounds_and_top hδ hZBounded (le_refl ⌊R / δ⌋₊)
  have hStepEq10 : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (AuxiliaryTheory.LatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (AuxiliaryTheory.GridBounded.box_step_eq_discrete_conv hδ my hZBounded c)
  rw [hStepEq10]
  refine AuxiliaryTheory.integral_ceil_div_eq_sum hδ (fun i : ℤ => χ (AuxiliaryTheory.LatticeConvolution.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have hStepTop : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hCountEq]
      exact hDataZ.anti (by omega)
    have h1 : AuxiliaryTheory.LatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := AuxiliaryTheory.LatticeConvolution.inf_le_conv hY hDataZ.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [hCoeffDecomp, hStepTop, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [AuxiliaryTheory.LatticeConvolution.conv_eq_bot_of_two_mul_lt hDataZ hi, hbot]

theorem integral_conv_ge_add_sub_log_error {𝔏 : Type} [CompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : Filtration2 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (hDeltaLe17 : δ ≤ R)
    (my : GridBounded y δ R) (hZBounded : GridBounded z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr hDeltaLe17
  obtain ⟨q, hq, hqb⟩ := AuxiliaryTheory.exists_dyadic_cover_log_bound hx
  obtain ⟨hY, hCoeffDecomp⟩ := AuxiliaryTheory.GridBounded.sample_bounds_and_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨hDataZ, hCountEq⟩ := AuxiliaryTheory.GridBounded.sample_bounds_and_top hδ hZBounded (le_refl ⌊R / δ⌋₊)
  have hTransfer := AuxiliaryTheory.LatticeConvolution.sum_conv_dyadic_bound hY hDataZ hq (hCoeffDecomp.trans hCountEq.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at hTransfer
  beta_reduce at hTransfer
  rw [integral_step_eq_grid_sum χ hbot htop hδ my, integral_step_eq_grid_sum χ hbot htop hδ hZBounded,
    integral_conv_eq_grid_sum χ hbot htop hδ my hZBounded]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have hDeltaLe : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left hTransfer hδ.le
  have h5 := mul_le_mul_of_nonneg_left hDeltaLe he
  nlinarith [h4, h5]

end ZeroEstimates.Field
