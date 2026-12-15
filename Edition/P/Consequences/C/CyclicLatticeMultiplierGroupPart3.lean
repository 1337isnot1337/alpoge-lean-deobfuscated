/- Reading edition
Proves that nonzero multipliers between two period lattices generate a cyclic group
collectively when the source lattice has only integer endomorphisms.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart3
public import P.Consequences.C.CommonMultiplierForNestedPeriodLatticesPart3
public import P.Consequences.P.PeriodLatticeRescalingLawsPart3

@[expose] public section

namespace ArithmeticResults

theorem exists_multiplier_generator_of_no_cm {L₁ L₂ : PeriodPair}
    (productConfig : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ multiplierSubgroup L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ multiplierSubgroup L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ multiplierSubgroup L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := exists_rescaled_period_pair L₂ hα0
  obtain ⟨n, hn, hnBound⟩ := exists_pos_mul_mem_of_lattice_le (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have hnNonneg : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 hnNonneg
  have hint : ∀ β ∈ multiplierSubgroup L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := productConfig (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := hnBound _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((multiplierSubgroup L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have hkZeroMemComap : k₀ ∈ (multiplierSubgroup L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using hkZeroMemComap, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have hnMemComap : (n : ℤ) ∈ (multiplierSubgroup L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at hnMemComap
    obtain ⟨m, hm⟩ := hnMemComap
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have hkMem7 : k ∈ (multiplierSubgroup L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at hkMem7
    obtain ⟨m, rfl⟩ := hkMem7
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end ArithmeticResults
