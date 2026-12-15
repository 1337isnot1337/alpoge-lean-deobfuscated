/- Reading edition
Shows that if a weight-two cusp form on Γ0(M) slashed by diag(1,p) is invariant under
translation T, then its first q-expansion coefficient a1 vanishes.
-/

module
public import P.Consequences.D.DiagonalScalingMatrix
public import P.Consequences.F.FractionalPeriodKillsFirstCoefficient

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem coeff_one_eq_zero_of_diag_slash_T_invariant {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : hasIntegralQCoefficients f a)
    (hT : (⇑f ∣[(2 : ℤ)] diagOneP p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] diagOneP p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hCp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hDetAux4 : (diagOneP p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, coe_diagOneP, Matrix.det_fin_two]
  have hSmulCompat : ∀ z : ℍ, ((diagOneP p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (hDetAux4 ▸ hpos)]
    simp [num, denom, coe_diagOneP]
  have hSlash2 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] diagOneP p) z = f (diagOneP p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, hDetAux4]
    simp [σ, hDetAux4, hpos, denom, coe_diagOneP]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : diagOneP p • w = τ := by
      ext
      rw [hSmulCompat]
      simp [w]
      field_simp
    have e2 : diagOneP p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [hSmulCompat, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have hCardLe : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, hSlash2, hSlash2, modular_T_smul, e1, e2] at h1
    rw [hCardLe, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero hCp) (by simpa using h1)
  have h₁ := first_coeff_zero_of_fractional_period hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end ArithmeticResults
