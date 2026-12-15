/- Reading edition
Deduces that critical-strip zeros of primitive Dirichlet characters of modulus other than
one lie on the critical line under the right-half-plane zero-free hypothesis.
-/

module

public import P.ZeroEstimates.D.DirichletZeroFreeRegionAndGRH

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem primitive_zero_re_eq_half_of_zero_free (hH : dirichletZeroFreeRightHalfPlane) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hN : N ≠ 1) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) (hz : χ.LFunction s = 0) : s.re = 1 / 2 := by
  classical
  have hChiNeOne : χ ≠ 1 := by
    rintro rfl
    have h1 : (1 : DirichletCharacter ℂ N).conductor = N := hχ
    rw [DirichletCharacter.conductor_one] at h1
    exact hN h1.symm
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hinv : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact hχ
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at h0
    have hg : χ.gammaFactor s ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos h0
      · rw [ho.gammaFactor_def]
        refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
        rw [Complex.add_re, Complex.one_re]
        linarith
    have hc : χ.completedLFunction s = 0 := by
      have h2 := χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)
      rw [hz, eq_comm, div_eq_zero_iff] at h2
      exact h2.resolve_right hg
    have hfe := hinv.completedLFunction_one_sub s
    rw [inv_inv, hc, mul_zero] at hfe
    have hL : (χ⁻¹).LFunction (1 - s) = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inr hN), hfe, zero_div]
    have hHalfLtOneSubSRe : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact hH N χ⁻¹ (1 - s) hHalfLtOneSubSRe (Or.inl (inv_ne_one.mpr hChiNeOne)) hL
  · exact heq
  · exact absurd hz (hH N χ s hgt (Or.inl hChiNeOne))

end ZeroEstimates.FieldBounds
