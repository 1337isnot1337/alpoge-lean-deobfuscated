/- Reading edition
Uses Galois correspondence and Hecke L-function continuation to show each induced Euler
product extends to an entire function of polynomial growth on Re s ≥ −1/2.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.P.PrincipalHeckeCharacterTriviality
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.H.HeckeLSeriesFromArtinLog
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField

private theorem exists_field_fixing_subgroup {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ∃ F : IntermediateField ℚ M, fixingSubgroup3 F M = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  ext σ
  change (∀ x : IntermediateField.fixedField H,
      σ (algebraMap (IntermediateField.fixedField H) M x) =
        algebraMap (IntermediateField.fixedField H) M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField H : IntermediateField ℚ M) : Set M)
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h ⟨y, hy⟩
  · intro h x
    exact h x x.2

private theorem lseries_residue_vanishes {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) {ξ f : ℂ → ℂ}
    (hXiDiff : Differentiable ℂ ξ)
    (hXiClosure : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.archimedeanGammaFactor2 s * c.lFunction s)
    (hXiOne : ξ 1 = 0) (hfd : Differentiable ℂ f)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lFunction s) :
    f 1 = 0 := by
  have hInvDifferentiable : Differentiable ℂ fun s => (c.archimedeanGammaFactor2 s)⁻¹ := by
    have h : (fun s => (c.archimedeanGammaFactor2 s)⁻¹) = fun s =>
        ((Complex.Gammaℝ s)⁻¹) ^ (NumberField.InfinitePlace.nrRealPlaces K - c.realSignPlaces.card) *
          ((Complex.Gammaℝ (s + 1))⁻¹) ^ c.realSignPlaces.card *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
      funext s
      simp only [HeckeCharacter.archimedeanGammaFactor2, mul_inv, inv_pow]
    rw [h]
    have h1 : Differentiable ℂ fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
    exact ((Complex.differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set g : ℂ → ℂ := fun s => ξ s * (s⁻¹ * (c.archimedeanGammaFactor2 s)⁻¹) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    have hZNeZero : z ≠ 0 := by
      rintro rfl
      simp [hU] at hz
    exact ((hXiDiff z).mul ((differentiableAt_id.inv hZNeZero).mul (hInvDifferentiable z))).differentiableWithinAt
  have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hfg : Set.EqOn f g U := by
    refine (hfd.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]) ?_
    filter_upwards [hV] with s hs
    have hs' : 1 < s.re := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hΓ : c.archimedeanGammaFactor2 s ≠ 0 := by
      simp only [HeckeCharacter.archimedeanGammaFactor2]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hfeq s hs']
    show (s - 1) * c.lFunction s = ξ s * (s⁻¹ * (c.archimedeanGammaFactor2 s)⁻¹)
    rw [hXiClosure s hs', show s * (s - 1) * c.archimedeanGammaFactor2 s * c.lFunction s * (s⁻¹ * (c.archimedeanGammaFactor2 s)⁻¹)
      = (s * s⁻¹) * (c.archimedeanGammaFactor2 s * (c.archimedeanGammaFactor2 s)⁻¹) * ((s - 1) * c.lFunction s) by ring,
      mul_inv_cancel₀ hs0, mul_inv_cancel₀ hΓ, one_mul, one_mul]
  rw [hfg (show (1 : ℂ) ∈ U by simp [hU])]
  simp only [hg, hXiOne, zero_mul]

private theorem exists_quotient_entire_bound {f L : ℂ → ℂ} (hfd : Differentiable ℂ f) (hf1 : f 1 = 0)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) {C B : ℝ}
    (hfb : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 1 < s.re → F s = L s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  have hFDiff2 : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
  have hDslopeEqDiv : ∀ s : ℂ, s ≠ 1 → dslope f 1 s = f s / (s - 1) := by
    intro s hs
    rw [dslope_of_ne f hs, slope_def_field, hf1, sub_zero]
  obtain ⟨M0, hClosedBallBound⟩ :=
    (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn hFDiff2.continuous.continuousOn
  refine ⟨dslope f 1, hFDiff2, fun s hs => ?_, max C 0 + max M0 0, max B 0, fun s hs => ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    rw [hDslopeEqDiv s hs1, hfeq s hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
  · have hx1 : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hX : (1 : ℝ) ≤ (1 + ‖s‖) ^ max B 0 := Real.one_le_rpow hx1 (le_max_right B 0)
    have hXB : (1 + ‖s‖) ^ B ≤ (1 + ‖s‖) ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B 0)
    have hpos : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) B
    have hMaxCNonneg := le_max_right C 0
    have hM := le_max_right M0 0
    by_cases hd : ‖s - 1‖ ≤ 1
    · have hb := hClosedBallBound s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      nlinarith [le_max_left M0 0, mul_nonneg hM (sub_nonneg.mpr hX),
        mul_nonneg hMaxCNonneg (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]
    · push_neg at hd
      have hs1 : s ≠ 1 := by
        rintro rfl
        norm_num at hd
      have hb : ‖dslope f 1 s‖ ≤ ‖f s‖ := by
        rw [hDslopeEqDiv s hs1, norm_div]
        exact div_le_self (norm_nonneg _) hd.le
      have hf := hfb s hs
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hpos,
        mul_le_mul_of_nonneg_left hXB hMaxCNonneg,
        mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem exists_entire_induced_euler (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (H : Subgroup Gal(M/ℚ))
    (ψ : H →* ℂˣ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) s)) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  classical
  obtain ⟨baseField, rfl⟩ := exists_field_fixing_subgroup H
  let e : Gal(M/baseField) →* fixingSubgroup3 baseField M :=
    { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  set ψ' : Gal(M/baseField) →* ℂˣ := ψ.comp e
  have he : ∀ h : fixingSubgroup3 baseField M, e (toRelativeGal h) = h :=
    fun h => Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have hind : inducedCharacter (fixingSubgroup3 baseField M) ψ = inducedFunction2 (fixingSubgroup3 baseField M) (pullbackClassFunction fun g => (ψ' g : ℂ)) := by
    funext g
    unfold inducedCharacter
    congr 1
  obtain ⟨c, hc, -⟩ := hR baseField M ψ'
  have hrc : matchesAtFinitePrimes ψ' c := hc
  have hL : ∀ s : ℂ, 1 < s.re →
      Complex.exp (artinLogSeries (inducedCharacter (fixingSubgroup3 baseField M) ψ) s) = c.lFunction s := by
    intro s hs
    rw [hind, LocalFactors.series_induction_eq (fun g => (ψ' g : ℂ)) hs]
    exact LocalFactors.exp_artinLogSeries_eq_heckeLSeries ψ' c hrc hs
  obtain ⟨⟨ξ, hXiDiff, hXiClosure, hXiAux⟩, f, hfd, hfeq, C, B, hfb⟩ := hH baseField c
  by_cases hψ : ψ = 1
  · refine ⟨f, hfd, fun s hs => ?_, C, B, hfb⟩
    rw [hfeq s hs, hL s hs, trivialIndicator, if_pos hψ, pow_one]
  · have hnp : ¬ c.IsPrincipalCharacter := by
      intro hP
      apply hψ
      have h1 := character_trivial_of_principal ψ' c hrc hP
      refine MonoidHom.ext fun h => ?_
      have h2 : ψ' (toRelativeGal h) = 1 := by rw [h1]; rfl
      rw [MonoidHom.one_apply, ← he h]
      exact h2
    have hf1 := lseries_residue_vanishes c hXiDiff hXiClosure (hXiAux hnp).1 hfd hfeq
    obtain ⟨F, hFDiff2, hFEq, C', B', hFBound⟩ := exists_quotient_entire_bound hfd hf1 hfeq hfb
    refine ⟨F, hFDiff2, fun s hs => ?_, C', B', hFBound⟩
    rw [hFEq s hs, hL s hs, trivialIndicator, if_neg hψ, pow_zero, one_mul]

end ZetaTheory.AuxiliaryInterpolation
