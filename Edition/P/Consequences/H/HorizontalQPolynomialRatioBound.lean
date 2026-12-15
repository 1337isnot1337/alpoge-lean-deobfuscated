/- Reading edition
Bounds polynomial values in the q-parameter by a constant times their lower unipotent
transforms on a horizontal segment where the transformed values never vanish.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

theorem q_poly_le_mul_unipotent_on_segment (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) (hY : 0 < Y)
    (B : Polynomial ℂ)
    (hB : ∀ τ : ℍ, τ.im = Y → B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ)) ≠ 0) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • τ : ℍ))‖ := by
  let f : ℝ → ℍ := fun x ↦ UpperHalfPlane.mk ((x : ℂ) + (Y : ℂ) * Complex.I) (by simpa using hY)
  have hfc : Continuous f := Continuous.upperHalfPlaneMk (by fun_prop) _
  have hτ : ∀ τ : ℍ, τ.im = Y → f τ.re = τ := fun τ h ↦
    UpperHalfPlane.ext_re_im (by simp [f]) (by simp [f, h])
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  let S : Set ℝ := {x | |(M : ℝ) * x + 1| ≤ M * Y}
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop))
      ((Metric.isBounded_Icc (-(Y + 1)) (Y + 1)).subset fun x hx ↦ ?_)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (show |(M : ℝ) * x + 1| ≤ M * Y from hx)
    have hMOneLe : (1 : ℝ) ≤ M := by exact_mod_cast hM
    constructor <;> nlinarith
  have hSNonempty : S.Nonempty := ⟨-1 / M, by
    have h0 : (M : ℝ) * (-1 / M) + 1 = 0 := by field_simp; ring
    show |(M : ℝ) * (-1 / M) + 1| ≤ M * Y
    rw [h0, abs_zero]
    positivity⟩
  let g₁ : ℝ → ℝ := fun x ↦ ‖B.eval (Function.Periodic.qParam 1 (f x))‖
  let g₂ : ℝ → ℝ := fun x ↦ ‖B.eval (Function.Periodic.qParam 1 (lowerUnipotent3 M • f x : ℍ))‖
  have hg₁ : Continuous g₁ :=
    continuous_norm.comp (B.continuous.comp
      (Function.Periodic.continuous_qParam.comp (UpperHalfPlane.continuous_coe.comp hfc)))
  have hg₂ : Continuous g₂ :=
    continuous_norm.comp (B.continuous.comp (Function.Periodic.continuous_qParam.comp
      (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul (lowerUnipotent3 M : GL (Fin 2) ℝ)).comp hfc))))
  obtain ⟨x₀, -, hx₀⟩ := hSc.exists_isMinOn hSNonempty hg₂.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := hSc.exists_isMaxOn hSNonempty hg₁.continuousOn
  have hm₁ : 0 < g₂ x₀ := norm_pos_iff.mpr (hB (f x₀) (by simp [f]))
  refine ⟨max 1 (g₁ x₁ / g₂ x₀), le_max_left _ _, fun τ hTauMem hTauBound ↦ ?_⟩
  have hx : τ.re ∈ S := hTauBound
  calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ = g₁ τ.re := by simp only [g₁, hτ τ hTauMem]
    _ ≤ g₁ x₁ := isMaxOn_iff.mp hx₁ _ hx
    _ = g₁ x₁ / g₂ x₀ * g₂ x₀ := (div_mul_cancel₀ _ hm₁.ne').symm
    _ ≤ max 1 (g₁ x₁ / g₂ x₀) * g₂ x₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm₁.le
    _ ≤ max 1 (g₁ x₁ / g₂ x₀) * g₂ τ.re :=
        mul_le_mul_of_nonneg_left (isMinOn_iff.mp hx₀ _ hx) (zero_le_one.trans (le_max_left _ _))
    _ = _ := by simp only [g₂, hτ τ hTauMem]

end ArithmeticResults
