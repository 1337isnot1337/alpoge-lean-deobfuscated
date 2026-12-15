/- Reading edition
Transfers the integrality of lattice-preserving complex scalars from compatible period
pairs to the normalized lattice determined by their period ratio.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem normalized_lattice_multiplier_is_int {W : WeierstrassCurve ℂ}
    (hW : ∀ L : PeriodPair, IsCompatiblePeriodPair W L → ∀ α : ℂ,
      (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n)
    (Λ : PeriodPair) (hΛ : IsCompatiblePeriodPair W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (α : ℂ)
    (hα : ∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) : ∃ n : ℤ, α = n := by
  have h2 : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have ht : (τ : ℂ) * Λ.ω₂ = Λ.ω₁ := by rw [hτ, div_mul_cancel₀ _ h2]
  refine hW Λ hΛ α fun ω hω => ?_
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hmem : (n : ℂ) + m * (τ : ℂ) ∈ (periodPairOf τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨n, m, by simp [periodPairOf]⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 (hα _ hmem)
  simp only [periodPairOf, mul_one] at hab
  exact PeriodPair.mem_lattice.2 ⟨b, a, by linear_combination Λ.ω₂ * hab + (α * m - b) * ht⟩

end ArithmeticResults
