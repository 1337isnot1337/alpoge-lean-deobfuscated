/- Reading edition
Shows that when the endomorphism multipliers lie in ℤ + ℤω, every multiplier between two
lattices becomes an integral ℤ[ω] multiple of a fixed nonzero one after scaling by some
positive N.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart2
public import P.Consequences.C.CommonMultiplierForNestedPeriodLatticesPart2
public import P.Consequences.P.PeriodLatticeRescalingLawsPart2

@[expose] public section

namespace ArithmeticResults

theorem exists_common_denominator_multipliers {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ multiplierSubgroup L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂) (hBetaZeroNe : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ multiplierSubgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair L₂ hBetaZeroNe
  obtain ⟨N, hN, hNLe⟩ := exists_pos_mul_mem_of_lattice_le (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ hBetaZeroNe]; exact hβ z hz)
    have := hNLe _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end ArithmeticResults
