/- Reading edition
Assuming analytic continuation for Hecke L-functions, shows that a nonprincipal Hecke
character has an L-series bounded on real s in (1,2], using that the inverse gamma factor
is entire and nonvanishing for Re s > 0.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma differentiable_inv_gammaFactor {K : Type} [Field K] [NumberField K]
    (c : HeckeCharacter K) : Differentiable ℂ (fun s => (c.heckeGammaFactor s)⁻¹) := by
  have hInvGammaFactorEq : (fun s => (c.heckeGammaFactor s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.realSignPlaces.card) * (Gammaℝ (s + 1))⁻¹ ^ c.realSignPlaces.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [HeckeCharacter.heckeGammaFactor, mul_inv, inv_pow]
  rw [hInvGammaFactorEq]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma gammaFactor_ne_zero_of_re_pos {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K)
    (s : ℂ) (hs : 0 < s.re) : c.heckeGammaFactor s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold HeckeCharacter.heckeGammaFactor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem lSeries_bounded_near_one_of_nonprincipal (hH : heckeAnalyticContinuation) {K : Type} [Field K]
    [NumberField K] (c : HeckeCharacter K) (hc : ¬ c.IsPrincipalCharacter) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.lSeries s‖ ≤ B := by
  obtain ⟨⟨ξ, hXiDiff, hξ, hXiImp⟩, -⟩ := hH K c
  obtain ⟨hXiAtOne, -⟩ := hXiImp hc
  set g : ℂ → ℂ := fun s => (c.heckeGammaFactor s)⁻¹ with hgDef2
  have hgd : Differentiable ℂ g := differentiable_inv_gammaFactor c
  set h : ℂ → ℂ := fun s => ξ s * g s with hHDef2
  have hhDiff : Differentiable ℂ h := hXiDiff.mul hgd
  have hhAtOne : h 1 = 0 := by simp [hHDef2, hXiAtOne]
  set u : ℂ → ℂ := dslope h 1 with huDef
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hhDiff.differentiableOn
  have hSubOneMulUEq : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero hhAtOne s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.lSeries s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.heckeGammaFactor s * g s = 1 :=
      mul_inv_cancel₀ (gammaFactor_ne_zero_of_re_pos c s (by linarith))
    have key : (s - 1) * (s * c.lSeries s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.lSeries s)
          = s * (s - 1) * c.lSeries s * (c.heckeGammaFactor s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (hSubOneMulUEq s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 hsLeTwo => ?_⟩
  have hOneLtReS : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, hsLeTwo⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s hOneLtReS
  have hnorm : ‖(s : ℂ)‖ * ‖c.lSeries s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have hNormCastS : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hNormCastS] at hnorm
  have h0 : 0 ≤ ‖c.lSeries s‖ := norm_nonneg _
  nlinarith

end ResidueRing

end RayNormReciprocity

end Deduction2
