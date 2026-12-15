/- Reading edition
Bounds each indexed multiplicity by its assigned count, proves vanishing at and beyond the
prescribed depth, and establishes nonnegativity of the associated real function.
-/

module

public import P.Zeta.B.BucketSumsVersusAverage

@[expose] public section

namespace ZetaTheory.DepthMultiplicity

open ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.ParameterEstimates

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem multiplicity_le_count {ι : Type} [Fintype ι] [DecidableEq ι] (D : ProfileCodeData F) {depth2 K0 : ℕ} {η β₀ : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (n : LabelIndex D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : profileAssignment L D num component2 depth2 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = component2 k
    · simp only [profileAssignment, hτ, ↓reduceIte]
      exact hDepthParams.g_le_n _ _ _
    · simp only [profileAssignment, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [profileAssignment]
    exact hDepthParams.g_prime_le _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem multiplicity_eq_zero_of_depth_le {ι : Type} [Fintype ι] [DecidableEq ι] (D : ProfileCodeData F) {depth2 K0 : ℕ} {η β₀ : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (n : LabelIndex D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : depth2 ≤ j) : profileAssignment L D num component2 depth2 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = component2 k
    · simp only [profileAssignment, hτ, ↓reduceIte, reverseShift]
      by_contra hNonzero
      have := (hDepthParams.g_supp _ _ _ hNonzero).1
      omega
    · simp only [profileAssignment, hτ, ↓reduceIte]
  · simp only [profileAssignment, reverseShift]
    by_contra hNonzero
    have := (hDepthParams.g_prime_supp _ _ _ _ hNonzero).1
    omega

omit [IsGalois ℚ L] in
theorem shifted_count_function_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (D : ProfileCodeData F) (depth2 : ℕ) (η : ℝ)
    (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ averagedWeightedSum L D depth2 η component2 num start τ u := by
  unfold averagedWeightedSum stepSum
  apply Finset.sum_nonneg
  intro i _
  unfold shiftedStepFunction
  split_ifs
  · simp only [averagedProfile]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [optionProfile, reversedProfileReal]
  · exact le_rfl

end ZetaTheory.DepthMultiplicity
