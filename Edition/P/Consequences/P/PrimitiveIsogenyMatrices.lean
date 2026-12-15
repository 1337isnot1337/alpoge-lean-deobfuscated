/- Reading edition
Shows that for lattices without complex multiplication, compatible integer matrices
between τ1 and τ2 are integer multiples of one primitive matrix, and self compatible
matrices are scalar.
-/

module
public import P.Consequences.U.UniqueMatrixOfLatticeMultiplier
public import P.Consequences.C.CyclicLatticeMultiplierGroup

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma quotient_smul (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    detAutomorphyQuotient (k • X) τ = k * detAutomorphyQuotient X τ := by
  unfold detAutomorphyQuotient
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma affineCompatible_smul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : IsMobiusTransform X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : IsMobiusTransform (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma affineCompatible_one_self (τ : ℍ) : IsMobiusTransform 1 τ τ :=
  ⟨by simp, by simp⟩

theorem exists_primitive_compatible {τ₁ τ₂ : ℍ}
    (hExpFactor : ∀ α : ℂ, (∀ ω ∈ (periodPairOf τ₁).lattice, α * ω ∈ (periodPairOf τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, IsMobiusTransform X τ₁ τ₂) :
    ∃ X₀, IsMobiusTransform X₀ τ₁ τ₂ ∧ ∀ X, IsMobiusTransform X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, hBetaZeroNe, hgen⟩ := exists_multiplier_generator_of_no_cm hExpFactor
    (det_quotient_mem_multipliers hX) (det_automorphy_quotient_ne_zero hX)
  obtain ⟨X₀, hXZero2, hμ₀⟩ := exists_matrix_of_multiplier hβ₀ hBetaZeroNe
  refine ⟨X₀, hXZero2, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (det_quotient_mem_multipliers hY)
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    exact det_automorphy_quotient_ne_zero hY (by simpa using hk)
  refine ⟨k, matrix_eq_of_det_quotient_eq hY (affineCompatible_smul hXZero2 hKNeZero) ?_⟩
  rw [quotient_smul, hμ₀, hk]

theorem self_compatible_scalar {τ : ℍ}
    (hExpFactor : ∀ α : ℂ, (∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : IsMobiusTransform X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := hExpFactor _ (det_quotient_mem_multipliers hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact det_automorphy_quotient_ne_zero hX (by simpa using hc)
  refine ⟨c, matrix_eq_of_det_quotient_eq hX (affineCompatible_smul (affineCompatible_one_self τ) hc0) ?_⟩
  rw [quotient_smul, hc]
  simp [detAutomorphyQuotient]

end ArithmeticResults.DegreeTheory
