/- Reading edition
P.M48102 · How do we remove the gamma factor and s(s − 1) for a nonprincipal Hecke character?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 5).
Imports `P.M33870` (`P.Analytic.H.HeckeCharactersAndAnalyticHypotheses`, line 2, supplying
`HeckeCharacter` `w043154`, `heckeGammaFactor` `v368909`, `IsPrincipalCharacter` `v137734`, `lSeries`
`w040367`, and `heckeAnalyticContinuation` `w632576`) and `P.M20871`
(`P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH`, line 3, unused in the body).

Main theorem: `exists_entire_pole_removed_lSeries` (`w434814`, source lines 36–84).
Assumes `hhk : heckeAnalyticContinuation` (an assumed hypothesis, not proved here) and a Hecke
character `c : HeckeCharacter K` over a number field `K : Type`. Produces an entire function
`f : ℂ → ℂ` (`Differentiable ℂ f`) such that for every `s : ℂ` with `1 < s.re`,
  f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s.
The theorem asserts neither uniqueness of `f`, nor an explicit formula for `s.re ≤ 1`, nor
`f 1 ≠ 0` (and discards the polynomial growth bound carried by `hhk` on `-1 / 2 ≤ s.re`).

1. Reciprocal gamma factor (`differentiable_inv_gamma_factor`, `w838323`, 13–23).
   Writes `(c.heckeGammaFactor s)⁻¹` as `(Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.realSignPlaces.card) *
   (Gammaℝ (s + 1))⁻¹ ^ c.realSignPlaces.card * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K`. Because
   `Gammaℝ⁻¹` and `Gammaℂ⁻¹` are entire on all of `ℂ` (vanishing at the poles of `Gammaℝ` on
   `s.re ≤ 0`), `(c.heckeGammaFactor ·)⁻¹` is differentiable everywhere on `ℂ`.
2. Nonvanishing on the right half-plane (`gamma_factor_ne_zero_of_re_pos`, `w397253`, 25–33).
   For `0 < s.re`, `Gammaℝ s ≠ 0` and `Gammaℝ (s + 1) ≠ 0`, and `Gammaℂ s = Gammaℝ s *
   Gammaℝ (s + 1) ≠ 0`, so `c.heckeGammaFactor s ≠ 0`.
3. Principal case (40–43). When `c.IsPrincipalCharacter` holds, returns the second witness `f₀` from
   `hhk K c` directly, which is entire and equals `(s - 1) * c.lSeries s` for `1 < s.re`.
4. Non-principal case (44–84). When `¬ c.IsPrincipalCharacter`, `hhk K c` gives an entire `ξ` with
   `ξ s = s * (s - 1) * c.heckeGammaFactor s * c.lSeries s` for `1 < s.re` and `ξ 1 = 0`, `ξ 0 = 0`
   (44). Setting `h s := ξ s * (c.heckeGammaFactor s)⁻¹` (47–50), `h` is entire with `h 0 = 0` and
   `h 1 = 0`. Setting `u := dslope h 0` (51–61) yields an entire function with `s * u s = h s`
   and `u 1 = 0`; taking `f := dslope u 1` (62–84) yields an entire function with
   `s * (s - 1) * f s = h s`. For `1 < s.re`, `s ≠ 0`, `s - 1 ≠ 0`, and `0 < s.re` gives
   `c.heckeGammaFactor s * (c.heckeGammaFactor s)⁻¹ = 1`, so cancelling `s * (s - 1)` leaves `f s = c.lSeries s`.

Small-case check: for `K = ℚ` (`nrRealPlaces ℚ = 1`, `nrComplexPlaces ℚ = 0`) and a non-principal
character `c`, `c.realSignPlaces.card ∈ {0, 1}`, so `c.heckeGammaFactor s` is `Gammaℝ s` (card `0`) or
`Gammaℝ (s + 1)` (card `1`), both nonzero at `s = 2`, giving `f 2 = c.lSeries 2`; for the trivial
character on `ℚ`, the principal branch yields `f 2 = (2 - 1) * c.lSeries 2 = c.lSeries 2`.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma differentiable_inv_gamma_factor (c : HeckeCharacter K) :
    Differentiable ℂ (fun s => (c.heckeGammaFactor s)⁻¹) := by
  have hInvGammaFactorEq : (fun s => (c.heckeGammaFactor s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.realSignPlaces.card) * (Gammaℝ (s + 1))⁻¹ ^ c.realSignPlaces.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [HeckeCharacter.heckeGammaFactor, mul_inv, inv_pow]
  rw [hInvGammaFactorEq]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma gamma_factor_ne_zero_of_re_pos (c : HeckeCharacter K) (s : ℂ)
    (hs : 0 < s.re) : c.heckeGammaFactor s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold HeckeCharacter.heckeGammaFactor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem exists_entire_pole_removed_lSeries (hhk : heckeAnalyticContinuation) (c : HeckeCharacter K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s := by
  obtain ⟨⟨ξ, hXiDifferentiable, hξ, hXiImp⟩, ⟨f₀, hF0Diff, hF0Eq, -⟩⟩ := hhk K c
  by_cases hc : c.IsPrincipalCharacter
  · refine ⟨f₀, hF0Diff, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact hF0Eq s hs
  · obtain ⟨hXiOneZero, hXiZero⟩ := hXiImp hc
    set g : ℂ → ℂ := fun s => (c.heckeGammaFactor s)⁻¹ with hgDef2
    have hgd : Differentiable ℂ g := differentiable_inv_gamma_factor c
    set h : ℂ → ℂ := fun s => ξ s * g s with hHDef2
    have hHDifferentiable : Differentiable ℂ h := hXiDifferentiable.mul hgd
    have hHZero : h 0 = 0 := by simp [hHDef2, hXiZero]
    have hHOneZero : h 1 = 0 := by simp [hHDef2, hXiOneZero]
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
      have hgf : c.heckeGammaFactor s * g s = 1 :=
        mul_inv_cancel₀ (gamma_factor_ne_zero_of_re_pos c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.lSeries s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := hMulUEqH s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.lSeries s * (c.heckeGammaFactor     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.lSeries s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end Deduction2.ZetaDivisibility
