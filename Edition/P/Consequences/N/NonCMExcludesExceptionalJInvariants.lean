/- Reading edition
Uses the behavior of Eisenstein series at ρ to help exclude j invariants 0 and 1728 for
nonsingular curves without complex multiplication.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.S.ScaledLatticeEisensteinInvariants
public import P.Consequences.M.ModularJAtEllipticFixedPoints
public import P.Consequences.C.ComplexMultiplicationAtSquareLattice

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField

private lemma e_four_rho_eq_zero : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  have h := modular_j_rho_eq_zero
  rw [modularJ, div_eq_zero_iff] at h
  exact pow_eq_zero_iff three_ne_zero |>.mp (h.resolve_right (ModularForm.discriminant_ne_zero _))

private lemma e_six_rho_ne_zero : ModularForm.E₆ UpperHalfPlane.ρ ≠ 0 := by
  intro h
  have h1 := j_sub_1728_eq UpperHalfPlane.ρ
  rw [modular_j_rho_eq_zero, h] at h1
  norm_num at h1

theorem j_inv_ne_zero_of_no_cm {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : NoComplexMultiplication W) : jInv2 W ≠ 0 := by
  intro hj
  have hc₄ : W.c₄ = 0 := by
    rw [jInv2, div_eq_zero_iff] at hj
    exact pow_eq_zero_iff three_ne_zero |>.mp (hj.resolve_right hΔ)
  have hCSix2 : W.c₆ ≠ 0 := by
    intro hCurveCondition
    have hrel := W.c_relation
    rw [hc₄, hCurveCondition] at hrel
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hrel
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₆ ≠ 0 := (map_ne_zero σ).mpr hCSix2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ UpperHalfPlane.ρ / σ W.c₆ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) e_six_rho_ne_zero) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := scaledPeriodPair4 UpperHalfPlane.ρ μ hμ0 with hL
  have hper : IsCompatiblePeriodPair (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, scaled_lattice_g2_eq_eisenstein, e_four_rho_eq_zero, WeierstrassCurve.map_c₄, hc₄, map_zero]
      simp
    · rw [hL, scaled_lattice_g3_eq_eisenstein, WeierstrassCurve.map_c₆, hμ, hc]
      have hE := e_six_rho_ne_zero
      field_simp
  have hmul : ∀ ω ∈ L.lattice, (UpperHalfPlane.ρ : ℂ) * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * UpperHalfPlane.ρ := rfl
    rw [h1, h2]
    push_cast
    linear_combination (-(n : ℂ) * μ) * UpperHalfPlane.ρ_sq
  obtain ⟨k, hk⟩ := h σ L hper _ hmul
  have hIm6 : (UpperHalfPlane.ρ : ℂ).im = 0 := by rw [hk]; simp
  exact UpperHalfPlane.ρ.im_pos.ne' hIm6

theorem j_inv_ne_1728_of_no_cm {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : NoComplexMultiplication W) : jInv2 W ≠ 1728 := by
  intro hj
  rw [jInv2, div_eq_iff hΔ] at hj
  have hCSix2 : W.c₆ = 0 := by
    have hrel := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination hj + hrel
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hc₄ : W.c₄ ≠ 0 := by
    intro h4
    rw [h4] at hj
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hj.symm
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₄ ≠ 0 := (map_ne_zero σ).mpr hc₄
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / σ W.c₄ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) eisenstein_four_at_i_ne_zero) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := scaledPeriodPair4 UpperHalfPlane.I μ hμ0 with hL
  have hper : IsCompatiblePeriodPair (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, scaled_lattice_g2_eq_eisenstein, WeierstrassCurve.map_c₄, hμ, hc]
      have hE := eisenstein_four_at_i_ne_zero
      field_simp
    · rw [hL, scaled_lattice_g3_eq_eisenstein, eisenstein_six_at_i_eq_zero, WeierstrassCurve.map_c₆, hCSix2, map_zero]
      simp
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨k, hk⟩ := h σ L hper Complex.I hmul
  have hIm6 := congrArg Complex.im hk
  simp at hIm6

end ArithmeticResults.DegreeTheory
