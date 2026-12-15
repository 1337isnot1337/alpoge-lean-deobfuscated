/- Reading edition
Assuming analytic continuation of Hecke L-functions, produces an entire function agreeing
with the Hecke L-series for Re s > 1, multiplied by (s − 1) when the character is
principal, using nonvanishing gamma factors.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma differentiable_inv_gamma_factor (c : HeckeCharacter K) :
    Differentiable ℂ (fun s => (c.gammaFactor2 s)⁻¹) := by
  have hInvGammaFactorEq : (fun s => (c.gammaFactor2 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.supportSet2.card) * (Gammaℝ (s + 1))⁻¹ ^ c.supportSet2.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [HeckeCharacter.gammaFactor2, mul_inv, inv_pow]
  rw [hInvGammaFactorEq]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma gamma_factor_ne_zero_of_re_pos (c : HeckeCharacter K) (s : ℂ)
    (hs : 0 < s.re) : c.gammaFactor2 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold HeckeCharacter.gammaFactor2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem exists_entire_pole_removed_lSeries (hhk : heckeAnalyticContinuation) (c : HeckeCharacter K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.isPrincipal2 then s - 1 else 1) * c.lSeries s := by
  obtain ⟨⟨ξ, hXiDifferentiable, hξ, hXiImp⟩, ⟨f₀, hF0Mem, hF0Spec, -⟩⟩ := hhk K c
  by_cases hc : c.isPrincipal2
  · refine ⟨f₀, hF0Mem, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact hF0Spec s hs
  · obtain ⟨hXiValue, hXiNeZero⟩ := hXiImp hc
    set g : ℂ → ℂ := fun s => (c.gammaFactor2 s)⁻¹ with hgDef2
    have hgd : Differentiable ℂ g := differentiable_inv_gamma_factor c
    set h : ℂ → ℂ := fun s => ξ s * g s with hHDef2
    have hHDifferentiable : Differentiable ℂ h := hXiDifferentiable.mul hgd
    have hHZero : h 0 = 0 := by simp [hHDef2, hXiNeZero]
    have hHOneZero : h 1 = 0 := by simp [hHDef2, hXiValue]
    set u : ℂ → ℂ := dslope h 0 with huDef
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hHDifferentiable.differentiableOn
    have hMulUEqH : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero hHZero s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [huDef, dslope_of_ne _ one_ne_zero, slope_def_field, hHOneZero, hHZero]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.gammaFactor2 s * g s = 1 :=
        mul_inv_cancel₀ (gamma_factor_ne_zero_of_re_pos c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.lSeries s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := hMulUEqH s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.lSeries s * (c.gammaFactor2     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.lSeries s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end Deduction2.ZetaDivisibility
