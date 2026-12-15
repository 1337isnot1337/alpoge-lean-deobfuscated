/- Reading edition
Derives the existence of a canonical height for homogeneous plane maps of degree at least
two, with its limit, nonnegativity and scaling invariance, from resultant facts and
conjugation estimates.
-/

import P.AdditionalResults.P.ProjectiveLineGLAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem hBound2_2 : HomogeneousMapProperties → LogHeightImageErrorBound → CanonicalHeightProperties := by
  intro m0 hStepBound27 de hde
  obtain ⟨C, hStepBound27⟩ := hStepBound27 de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have hDePos : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, hM0Spec⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.act2^[n] v ≠ 0 := fun v hWitness n => by
    induction n with
    | zero => exact hWitness
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ budget f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have hBudgetNonneg : 0 ≤ max C 1 * budget f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.act2^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.act2^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * budget f / 2 / 2 ^ n := fun v hWitness n => by
    have h := (hStepBound27 K f _ (it v hWitness n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.act2 (f.act2^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.act2^[n] v) / (de : ℝ) ^ n = (logHeight (f.act2 (f.act2^[n] v)) - de * logHeight (f.act2^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos hDePos _), div_div, ← pow_succ']
    exact div_le_div₀ hBudgetNonneg h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.act2^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hWitness f v)) :=
    fun v hWitness => (cauchySeq_of_le_geometric_two (step v hWitness)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → hWitness f (c • v) = hWitness f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.act2^[n] (c • v) = c' • f.act2^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, hM0Spec]⟩
    unfold hWitness
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := CoordinateFamily.exists_smul_projective_rep h0
    rw [e, scale v c hc]

end TwoEmbeddingInterpolation.Resultant3
