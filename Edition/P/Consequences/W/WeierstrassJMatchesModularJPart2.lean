/- Reading edition
If a Weierstrass curve is compatible with a period pair whose lattice equals a scaled
lattice spanned by μ and μτ, then c4³/Δ equals the modular j-value at τ.
-/

module
public import P.Consequences.S.ScaledUpperHalfPlanePeriodLatticesPart2
public import P.Consequences.S.ScaledLatticeEisensteinInvariantsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

theorem j_invariant_eq_of_lattice_eq_scaled {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsCompatiblePeriodPair W L) {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0)
    (h : L.lattice = (scaledPeriodPair4 τ μ hμ).lattice) : W.c₄ ^ 3 / W.Δ = modularJ τ := by
  obtain ⟨h₂, h₃⟩ := hL
  have hP : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hD : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hg₂ : L.g₂ = (scaledPeriodPair4 τ μ hμ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_sum_eq_of_lattice_eq h]
  have hg₃ : L.g₃ = (scaledPeriodPair4 τ μ hμ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_sum_eq_of_lattice_eq h]
  have hc₄ : W.c₄ = (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ τ / μ ^ 4 := by
    have := h₂.symm.trans (hg₂.trans (scaled_lattice_g2_eq_eisenstein τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have hC6Eq : W.c₆ = (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ τ / μ ^ 6 := by
    have := h₃.symm.trans (hg₃.trans (scaled_lattice_g3_eq_eisenstein τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have hΔ : W.Δ = (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant τ / μ ^ 12 := by
    apply mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0)
    rw [W.c_relation, hc₄, hC6Eq, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    field_simp
  rw [modularJ, hc₄, hΔ]
  field_simp

end ArithmeticResults
