/- Reading edition
Uses identity of analytic continuation to build an entire completion of an induced Euler
product by multiplying by s-powers and archimedean Gamma factors determined by
conjugation.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.P.PrincipalHeckeCharacterTriviality
public import P.Zeta.I.InducedCharacterFromFixedField
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.H.HeckeLSeriesFromArtinLog
public import P.Zeta.R.RealPlaceCountsViaInducedCharacters
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem eqOn_right_half_of_eq_right {Ξ R : ℂ → ℂ} (hXiDiff2 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := hXiDiff2.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hXiEventuallyEqR : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 hXiEventuallyEqR hs

theorem differentiableOn_gamma_completed (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hGammaShiftDiff : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (hGammaShiftDiff.pow b)).mul (hF s)

theorem exists_completed_induced_function (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hFEq : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (inducedCharacter H ψ 1 + inducedCharacter H ψ τ) / 2 ∧
      (b : ℂ) = (inducedCharacter H ψ 1 - inducedCharacter H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ trivialIndicator ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, hCProperty, hcR⟩ := hR (fixedField H) M (LocalFactors.CharacterMap.transportedCharacter H ψ)
  have hind : inducedCharacter H ψ =
      inducedCharacter (fixingSubgroup3 (fixedField H) M) (restrictCharacter (LocalFactors.CharacterMap.transportedCharacter H ψ)) := by
    rw [LocalFactors.CharacterMap.inducedCharacter_eq_inducedFunction_pullback]
    rfl
  obtain ⟨ha, hb⟩ := LocalFactors.induced_character_place_counts (LocalFactors.CharacterMap.transportedCharacter H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.realSignPlaces.card + nrComplexPlaces (fixedField H),
    c.realSignPlaces.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have hFRightHalfPlane : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * c.lFunction s := by
    intro s hs
    rw [hFEq s hs, LocalFactors.CharacterMap.inducedCharacter_eq_inducedFunction_pullback,
      LocalFactors.series_induction_eq (K := fixedField H) (fun g => (LocalFactors.CharacterMap.transportedCharacter H ψ g : ℂ)) hs,
      LocalFactors.exp_artinLogSeries_eq_heckeLSeries (LocalFactors.CharacterMap.transportedCharacter H ψ) c hCProperty hs]
  have hG : ∀ s : ℂ, c.archimedeanGammaFactor2 s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.realSignPlaces.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.realSignPlaces.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold HeckeCharacter.archimedeanGammaFactor2
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, hXiProperty, hXiAux, hXiNeZero⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact hXiProperty
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr hXiProperty.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine eqOn_right_half_of_eq_right ?_ (differentiableOn_gamma_completed F hF _ _ _) ?_
    · split_ifs
      · exact hXiProperty
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr hXiProperty.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have hSubOneNeZero : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : trivialIndicator ψ = 1 := by simp [trivialIndicator, hψ]
      rw [if_pos hψ, hXiAux s hs, hFRightHalfPlane s hs, hG s, he]
      ring
    · have he : trivialIndicator ψ = 0 := by simp [trivialIndicator, hψ]
      have hψ' : LocalFactors.CharacterMap.transportedCharacter H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((LocalFactors.CharacterMap.fixedFieldGalEquiv H).symm x)
        simpa [LocalFactors.CharacterMap.transportedCharacter] using this
      have hP : ¬ c.IsPrincipalCharacter := fun   hP => hψ' (character_trivial_of_principal _ c hCProperty hP)
      obtain ⟨hXiNonzeroLeft, hPSpec10⟩ := hXiNeZero hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, hXiNonzeroLeft, hPSpec10, hXiAux s hs, hFRightHalfPlane s hs, hG s, he]
      field_simp
      ring

end ZetaTheory.AuxiliaryInterpolation
