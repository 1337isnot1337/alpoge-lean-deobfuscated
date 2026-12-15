/- Reading edition
Shows that a field automorphism of ℂ fixing ω and preserving a commensurable multiplier
group acts on it by multiplication with a fixed twelfth root of unity.
-/

module
public import P.Consequences.R.RigidityOfLatticeMultipliersPart2

@[expose] public section

namespace ArithmeticResults

theorem multiplier_aut_eq_root_of_unity_mul {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multiplierSubgroup L₁ L₂)
    (hBetaZeroNe : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (hDivBound : ∀ β ∈ multiplierSubgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (hFixOmega : τ ω = ω)
    (hTauBound3 : ∀ β ∈ multiplierSubgroup L₁ L₂, τ β ∈ multiplierSubgroup L₁ L₂)
    (hActMem : ∀ β ∈ multiplierSubgroup L₁ L₂, τ.symm β ∈ multiplierSubgroup L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have hTauBetaZeroNe : τ β₀ ≠ 0 := fun h => hBetaZeroNe (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero hTauBetaZeroNe hBetaZeroNe
  have hTauBetaZeroEq : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ hBetaZeroNe]
  have hTauBeta : ∀ β ∈ multiplierSubgroup L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := hDivBound β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, hFixOmega, hTauBetaZeroEq] at h1
    have hNBound : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ hNBound
    linear_combination h1 - u * hab
  have huMulMem : ∀ β ∈ multiplierSubgroup L₁ L₂, u * β ∈ multiplierSubgroup L₁ L₂ := fun β hβ =>
    hTauBeta β hβ ▸ hTauBound3 β hβ
  have huInvAux : ∀ β ∈ multiplierSubgroup L₁ L₂, u⁻¹ * β ∈ multiplierSubgroup L₁ L₂ := by
    intro β hβ
    have hγ := hActMem β hβ
    have h1 : β = u * τ.symm β := by rw [← hTauBeta _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (eq_zero_of_multiplier_contraction huMulMem h hβ₀ hBetaZeroNe) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (eq_zero_of_multiplier_contraction huInvAux h' hβ₀ hBetaZeroNe) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have hSqrtLe3 : ∀ β ∈ multiplierSubgroup L₁ L₂, (u + u⁻¹) * β ∈ multiplierSubgroup L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (huMulMem β hβ) (huInvAux β hβ)
  obtain ⟨m, hTailBound⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ multiplierSubgroup L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ multiplierSubgroup L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (hSqrtLe3 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (eq_zero_of_multiplier_contraction hc hc1 hβ₀ hBetaZeroNe)
    linarith
  have hHalfBound : |(m : ℝ)| ≤ 2 := by
    rw [← hTailBound, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 hHalfBound).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 hHalfBound).2
    exact_mod_cast this
  have hQuadraticForm : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, hTailBound]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, hTauBeta⟩
  interval_cases m
  · push_cast at hQuadraticForm
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hQuadraticForm)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at hQuadraticForm
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * hQuadraticForm
  · push_cast at hQuadraticForm
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * hQuadraticForm
  · push_cast at hQuadraticForm
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * hQuadraticForm
  · push_cast at hQuadraticForm
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hQuadraticForm)
    rw [sub_eq_zero.1 h1]
    norm_num

end ArithmeticResults
