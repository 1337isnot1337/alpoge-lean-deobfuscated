/- Reading edition
Constructs a nonzero lattice multiplier fixed by all automorphisms over an embedded field
when their action on multipliers factors through an imaginary quadratic conjugation
action.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart3

@[expose] public section

namespace ArithmeticResults

private lemma quadratic_root_ne_conjugate {ω : ℂ} {t n : ℤ} (hOmega8 : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * hOmega8
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma symm_comp_eq_of_comp_eq {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma aut_trans_fixes_embedding {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem exists_fixed_nonzero_multiplier {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (hOmega8 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (hMulOmegaMem : ∀ β ∈ multiplierSubgroup L₁ L₂, β * ω ∈ multiplierSubgroup L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂) (hBetaZeroNe : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ multiplierSubgroup L₁ L₂, τ β ∈ multiplierSubgroup L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (trivialData2 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = β) :
    ∃ x ∈ multiplierSubgroup L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases imported_bound_spec : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, hBetaZeroNe, fun τ hτ => trivialData2 τ hτ (imported_bound_spec τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at imported_bound_spec
  obtain ⟨τ₁, hτ₁, hTauNe2⟩ := imported_bound_spec
  have hNonzero := quadratic_root_ne_conjugate hOmega8 ht
  have hTauEq6 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left hTauNe2
  have hDist8 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = τ₁ β := by
    intro τ hτ hFixOmega β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hFixOmega, hTauEq6]
    have := trivialData2 _ (aut_trans_fixes_embedding hτ (symm_comp_eq_of_comp_eq hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ multiplierSubgroup L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, hTauEq6, map_sub, map_intCast, hTauEq6]
      ring
    simpa using trivialData2 _ (aut_trans_fixes_embedding hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ multiplierSubgroup L₁ L₂, β + τ₁ β ∈ multiplierSubgroup L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with hFixOmega | hFixOmega
    · rw [map_add, trivialData2 τ hτ hFixOmega β hβ, trivialData2 τ hτ hFixOmega _ hβ']
    · rw [map_add, hDist8 τ hτ hFixOmega β hβ, hDist8 τ hτ hFixOmega _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have hBetaPow := hMulOmegaMem β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ hBetaPow
    refine ⟨_, hmem, ?_, hfix⟩
    have hTauBeta : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, hTauBeta, hTauEq6]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => hNonzero (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero hBetaZeroNe h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end ArithmeticResults
