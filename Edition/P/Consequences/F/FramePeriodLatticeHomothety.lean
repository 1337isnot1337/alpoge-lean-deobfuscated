/- Reading edition
Constructs compatible periods by rescaling a frame lattice and shows that without complex
multiplication every complex multiplier preserving the original lattice is integral.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.P.PeriodLatticeRescalingLaws
public import P.Consequences.L.LatticeInvariantsAsEisenstein
public import P.Consequences.L.LatticeAndModularJEquality

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma exists_scaling_of_cross_mul_eq {x₁ y₁ x₂ y₂ : ℂ} (h₁ : x₁ ^ 3 - y₁ ^ 2 ≠ 0)
    (h₂ : x₂ ^ 3 - y₂ ^ 2 ≠ 0) (key : x₁ ^ 3 * y₂ ^ 2 = x₂ ^ 3 * y₁ ^ 2) :
    ∃ μ : ℂ, μ ≠ 0 ∧ x₂ = μ ^ 4 * x₁ ∧ y₂ = μ ^ 6 * y₁ := by
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hy₁ : y₁ ≠ 0 := by rintro rfl; simp at h₁
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    have hy₂ : y₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ / y₁) (by norm_num : 0 < 6)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hy₂ (by simpa [hy₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by ring, by rw [hμ]; field_simp⟩
  by_cases hy₁ : y₁ = 0
  · subst hy₁
    have hy₂ : y₂ = 0 := by
      have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
      simpa [hx₁] using h0
    subst hy₂
    have hx₂ : x₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (x₂ / x₁) (by norm_num : 0 < 4)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      exact hx₂ (by simpa [hx₁, eq_comm] using hμ)
    exact ⟨μ, hμ0, by rw [hμ]; field_simp, by ring⟩
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl
    have hx₂ : x₂ = 0 := by
      have h0 : x₂ ^ 3 * y₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hy₁] using h0
    subst hx₂
    simp at h₂
  have hx₂ : x₂ ≠ 0 := by
    rintro rfl
    have h0 : x₁ ^ 3 * y₂ ^ 2 = 0 := by rw [key]; ring
    simp [hx₁, hy₂] at h0
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y₂ * x₁ / (y₁ * x₂)) (by norm_num : 0 < 2)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h0 : y₂ * x₁ / (y₁ * x₂) = 0 := by simpa [eq_comm] using hμ
    simp [hx₁, hx₂, hy₁, hy₂] at h0
  have h4 : μ ^ 4 = x₂ / x₁ := by
    rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ]
    field_simp
    linear_combination key
  refine ⟨μ, hμ0, by rw [h4]; field_simp, ?_⟩
  rw [show μ ^ 6 = μ ^ 2 * μ ^ 4 by ring, hμ, h4]
  field_simp

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem exists_compatible_scaled_period_pair (f : Frame W p L) (hΔ : W.Δ ≠ 0) (a : F →+* L) :
    ∃ (Λ : PeriodPair) (c : ℂ), IsCompatiblePeriodPair (W.map (f.ι.comp a)) Λ ∧ c ≠ 0 ∧
      ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c * ω := by
  have hDeltaNeZero : (W.map (f.ι.comp a)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hj : modularJ (f.τ a) = (W.map (f.ι.comp a)).c₄ ^ 3 / (W.map (f.ι.comp a)).Δ := by
    rw [← f.invariant a, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    simp [map_div₀, map_pow]
  have hEisDiffNe : latticeC4 (f.τ a) ^ 3 - latticeC6 (f.τ a) ^ 2 ≠ 0 := by
    intro h0
    apply latticeDisc_ne_zero (f.τ a)
    rw [latticeDiscriminant, h0, zero_div]
  have hC4C6Ne : (W.map (f.ι.comp a)).c₄ ^ 3 - (W.map (f.ι.comp a)).c₆ ^ 2 ≠ 0 := by
    rw [← (W.map (f.ι.comp a)).c_relation]
    exact mul_ne_zero (by norm_num) hDeltaNeZero
  have key : latticeC4 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c₆ ^ 2 =
      (W.map (f.ι.comp a)).c₄ ^ 3 * latticeC6 (f.τ a) ^ 2 := by
    have h := hj
    rw [← lattice_j_eq_modular_j (f.τ a), latticeJ, div_eq_div_iff (latticeDisc_ne_zero _) hDeltaNeZero,
      latticeDiscriminant] at h
    linear_combination -1728 * h + latticeC4 (f.τ a) ^ 3 * (W.map (f.ι.comp a)).c_relation
  obtain ⟨μ, hμ, h4, hMuSpec⟩ := exists_scaling_of_cross_mul_eq hEisDiffNe hC4C6Ne key
  obtain ⟨Λ, hmem, hg₂, hg₃, -⟩ := exists_rescaled_period_pair (periodPairOf (f.τ a)) hμ
  refine ⟨Λ, μ⁻¹, ⟨?_, ?_⟩, inv_ne_zero hμ, fun z => ?_⟩
  · rw [hg₂, h4, latticeC4]
    ring
  · rw [hg₃, hMuSpec, latticeC6]
    ring
  · rw [hmem]
    constructor
    · intro hz
      exact ⟨μ * z, hz, by rw [inv_mul_cancel_left₀ hμ]⟩
    · rintro ⟨ω, hω, rfl⟩
      rwa [mul_inv_cancel_left₀ hμ]

theorem frame_lattice_multiplier_is_integer (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hNoCM2 : NoComplexMultiplication W) (a : F →+* L)
    {α : ℂ} (hα : ∀ ω ∈ (periodPairOf (f.τ a)).lattice, α * ω ∈ (periodPairOf (f.τ a)).lattice) :
    ∃ n : ℤ, α = n := by
  obtain ⟨Λ, c, hΛ, -, hmem⟩ := exists_compatible_scaled_period_pair f hΔ a
  refine hNoCM2 (f.ι.comp a) Λ hΛ α fun z hz => ?_
  obtain ⟨ω, hω, rfl⟩ := (hmem z).1 hz
  exact (hmem _).2 ⟨α * ω, hα ω hω, by ring⟩

theorem frame_modular_j_ne_zero_and_1728 (f : Frame W p L) (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (a : F →+* L) :
    modularJ (f.τ a) ≠ 0 ∧ modularJ (f.τ a) ≠ 1728 := by
  have he : modularJ (f.τ a) = (f.ι.comp a) (jInv2 W) := (f.invariant a).symm
  rw [he]
  refine ⟨fun h => hj ((f.ι.comp a).injective (by rw [h, map_zero])),
    fun h => hj' ((f.ι.comp a).injective (by rw [h, map_ofNat]))⟩

end ArithmeticResults.DegreeTheory
