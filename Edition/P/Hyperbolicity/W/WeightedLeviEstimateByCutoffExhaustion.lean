/- Reading edition
Uses a sequence of smooth cutoffs and a weak closedness condition to bound the weighted
Levi integral over an open set by twice the weighted mass of the source.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WirtingerTestFunctionIntegration
import P.Hyperbolicity.C.CompactlySupportedWeightedLeviEstimate
import P.Hyperbolicity.L.LeviMeasurabilityAndWeightedIntegrability

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace ArithmeticCore.Hyperbolic2.CutoffWeightedLeviEstimate

open WeightedIntegrability

variable {n : ℕ}

theorem weighted_levi_integral_le_two_mul_mass (hW : weakHormanderBasicEstimate) {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω)
    {φ₀ φ ψ : ComplexVec n → ℝ} (hOmegaAux2 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ leviForm2 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hHessian : ∀ y ∈ Ω, ∀ v, leviForm2 φ₀ y v + 2 * normSq2 (fun j => exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j)) * normSq2 v ≤
      leviForm2 φ y v)
    (η : ℕ → ComplexVec n → ℝ) (b : ℝ) (hη : ∀ k, isTestFunctionOn Ω fun z => (η k z : ℂ))
    (hEtaBound9 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (hCutoff2 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : ComplexVec n → ComplexVec n) (t : ComplexVec n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (hMassFin : mass2 Ω (fun y => normSq2 (α y)) (φ - ψ) < ⊤) (hMassFinT : mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, isTestFunctionOn Ω θ → ∫ y in Ω, (∑ j, α y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, isTestFunctionOn Ω θ → ∀ j k, ∫ y in Ω, (α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have hOmegaMeas : MeasurableSet Ω := hOpen28.measurableSet
  have hEtaSmooth : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have hEtaDiff : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (hEtaSmooth k).differentiable (by simp) y
  set dzCutoff : ℕ → ComplexVec n → Fin n → ℂ := fun k y j => exists_conjugating (fun z => (η k z : ℂ)) y (restrictToVar j) with hDef19
  set dbarCutoff : ℕ → ComplexVec n → Fin n → ℂ := fun k y j => wirtingerDbar (fun z => (η k z : ℂ)) y (restrictToVar j) with hErrorBound6
  set cutoffAlpha : ℕ → ComplexVec n → ComplexVec n := fun k y => (η k y : ℂ) • α y with hIntegral22
  set residual : ℕ → ComplexVec n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * dzCutoff k y j with hStrictAtK
  set wedgeTerm : ℕ → Fin n → Fin n → ComplexVec n → ℂ := fun k j l y => α y l * dbarCutoff k y j - α y j * dbarCutoff k y l
    with hCoordDef4
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have hDerivContinuous2 : ∀ k j, Continuous fun y => dzCutoff k y j := fun k j => by
    have := hFc k; simp only [hDef19, exists_conjugating]; fun_prop
  have hDerivEtaContinuous : ∀ k j, Continuous fun y => dbarCutoff k y j := fun k j => by
    have := hFc k; simp only [hErrorBound6, wirtingerDbar]; fun_prop
  have hPsiMeas : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable hOmegaMeas
  have hPhiMeas : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable hOmegaMeas
  have hAlphaMeas : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (hCutoff2 y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with hBDef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((hCutoff2 y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have hDerivSqBound : ∀ y ∈ Ω, ∀ k j, ‖dzCutoff k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := norm_dz_le_fderiv_mul_norm (hEtaDiff k y) (restrictToVar j)
    have ha := norm_basis_vector_le_one j
    calc ‖dzCutoff k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have hDerivEtaSqBound : ∀ y ∈ Ω, ∀ k j, ‖dbarCutoff k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := norm_dbar_le_fderiv_mul_norm (hEtaDiff k y) (restrictToVar j)
    have ha := norm_basis_vector_le_one j
    calc ‖dbarCutoff k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have hAlphaIntegralFinite : ∫⁻ y in Ω, ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [mass2] using hMassFin.ne
  have hWeightedIntegralEq : mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [mass2, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have hTIntegralFinite : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← hWeightedIntegralEq]; exact hMassFinT.ne
  have hAlphaAEMeasurable : AEMeasurable (fun y => ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (hPhiMeas.sub hPsiMeas).neg)
    unfold normSq2
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hAlphaMeas j).norm.pow 2
  have hExpIdentity : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hExpMul : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have hResidualBound : ∀ k, ∀ y ∈ Ω, ‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (normSq2 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have hPointBound := hEtaBound9 k y
    have hs : ‖∑ j, α y j * dzCutoff k y j‖ ^ 2 ≤ normSq2 (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (norm_sum_mul_sq_le_sum_norm_sq_mul _ _).trans ?_
      gcongr
      · unfold normSq2; positivity
      · unfold normSq2
        calc ∑ j, ‖dzCutoff k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => hDerivSqBound y hy k j
          _ = _ := by simp
    have hCutoffNormLe2 : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPointBound.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) hPointBound.2
      exact pow_le_pow_left₀ (mul_nonneg hPointBound.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * dzCutoff k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * dzCutoff k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have hPointwise26 : ‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (normSq2 (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := norm_sub_sq_le_two_mul_add ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * dzCutoff k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have hExpPos := Real.exp_pos (-ψ y)
      rw [← hExpIdentity y]
      have hNormSqNonneg4 : 0 ≤ normSq2 (α y) := by unfold normSq2; positivity
      have key : ‖residual k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (normSq2 (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (normSq2 (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact hPointwise26
  have hWedgeWeightedBound : ∀ k j l, ∀ y ∈ Ω, ‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (normSq2 (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := norm_sub_sq_le_two_mul_add (α y l * dbarCutoff k y j) (α y j * dbarCutoff k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := norm_apply_sq_le_sum_norm_sq (α y) l
    have h2 := norm_apply_sq_le_sum_norm_sq (α y) j
    have h3 := hDerivEtaSqBound y hy k j
    have h4 := hDerivEtaSqBound y hy k l
    have hPointwise26 : ‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (normSq2 (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← hExpMul y]
      have he := Real.exp_pos (-φ y)
      have key : ‖wedgeTerm k j l y‖ ^ 2 ≤ 4 * B * (normSq2 (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have hNormSqNonneg4 : 0 ≤ normSq2 (α y) := by unfold normSq2; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) hNormSqNonneg4, mul_le_mul h2 h4 (by positivity) hNormSqNonneg4]
      calc _ ≤ 4 * B * (normSq2 (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact hPointwise26
  have hResidualMeas : ∀ k, AEStronglyMeasurable (residual k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (hEtaSmooth k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * dzCutoff k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable hPsiMeas.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hAlphaMeas j).mul (hDerivContinuous2 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have hPointwise26 := hResidualBound k y hy
    calc ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal hPointwise26
      _ = _ := by
        have hNormSqNonneg4 : 0 ≤ normSq2 (α y) := by unfold normSq2; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ normSq2 (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have hIntegralFinite : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (hPhiMeas.sub (hPsiMeas.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hTIntegralFinite,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hAlphaIntegralFinite⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have hPointwise26 := hWedgeWeightedBound k j l y hy
    calc ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal hPointwise26
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have hIntegralNeTop : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hAlphaIntegralFinite
  have hAEMeas2 : ∀ k, AEStronglyMeasurable (cutoffAlpha k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (hEtaSmooth k).continuous).aestronglyMeasurable).smul hα
  have hWedgeAEStronglyMeasurable : ∀ k j l, AEStronglyMeasurable (wedgeTerm k j l) (volume.restrict Ω) := fun k j l =>
    ((hAlphaMeas l).mul (hDerivEtaContinuous k j).aestronglyMeasurable).sub ((hAlphaMeas j).mul (hDerivEtaContinuous k l).aestronglyMeasurable)
  have hOutsideSupport : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      cutoffAlpha k y = 0 ∧ residual k y = 0 ∧ ∀ j l, wedgeTerm k j l y = 0 := by
    intro k y hy
    have h2 := fderiv_eq_zero_of_not_mem_tsupport hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [hIntegral22, h1], by simp [hStrictAtK, hDef19, exists_conjugating, h1, h2], fun j l => by simp [hCoordDef4, hErrorBound6, wirtingerDbar, h2]⟩
  have hGeneric : ∀ {E : Type} [NormedAddCommGroup E] (f : ComplexVec n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff hOmegaMeas).2 hf
  have hfin : ∀ (k : ℕ) (f w : ComplexVec n → ℝ) (G : ComplexVec n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw hwG hwSupp hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have hSetRelation := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono hSetRelation)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [hwG y fun h' => h (hSetRelation h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' hOmegaMeas fun y hy => ?_
          by_cases hInSupport : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y hInSupport
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hwSupp y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [hwG y hInSupport]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have hAlphaCoordIntegralFinite : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hAlphaIntegralFinite (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_apply_sq_le_sum_norm_sq _ _) (Real.exp_pos _).le))
  have hWeightContinuous : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have hDoubleWeightContinuous : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have hCutoffNormLe : ∀ k y, normSq2 (cutoffAlpha k y) ≤ normSq2 (α y) := by
    intro k y
    unfold normSq2
    refine Finset.sum_le_sum fun i _ => ?_
    have := hEtaBound9 k y
    simp only [hIntegral22, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (cutoffAlpha k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set cutoffSupport := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact cutoffSupport := (hη k).2.1
    have hSetRelation : cutoffSupport ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ cutoffSupport, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (hCutoff2 y (hSetRelation hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ cutoffSupport := fun y hy h => hy (hSetRelation h)
    have hIntegralEq : ∀ θ, isTestFunctionOn Ω θ → ∫ y, (∑ j, cutoffAlpha k y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, residual k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : ComplexVec n → ℂ := fun z => (η k z : ℂ) * θ z with hInt2
      have hThetaCutoff : isTestFunctionOn Ω θ' := WirtingerTestFunctionIntegration.test_function_mul_smooth_left hOpen28 (hη k).1.contDiffOn hθ
      have hDiff24 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have hEtaCastDiff : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hDerivProduct : ∀ y v, exists_conjugating θ' y v = η k y * exists_conjugating θ y v + θ y * exists_conjugating (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (hEtaCastDiff y) (hDiff24 y)
        simp only [exists_conjugating, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set integrand : ComplexVec n → ℂ := fun y => ∑ j, α y j * (θ y * dzCutoff k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * dzCutoff k y j * c) = (∑ j, α y j * dzCutoff k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have hPointwise : ∀ y, (∑ j, cutoffAlpha k y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * exists_conjugating θ' y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - integrand y := by
        intro y
        have h1 : ∑ j, α y j * exists_conjugating θ' y (restrictToVar j) =
            ∑ j, cutoffAlpha k y j * exists_conjugating θ y (restrictToVar j) + (∑ j, α y j * dzCutoff k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [hDerivProduct, hIntegral22, hDef19, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have pow_le_slot_degree_two : ∀ y, residual k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - integrand y := by
        intro y
        simp only [hBf, hStrictAtK, hInt2, hsum, ← E y]
        ring
      have hcomp : ∀ f : ComplexVec n → ℂ, ContinuousOn f Ω → ∀ {c : ComplexVec n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => integrable_mul_of_weighted_sq hOmegaMeas hθ.2.1 hθ.2.2 (hAlphaMeas j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (hAlphaCoordIntegralFinite j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable integrand (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ hWeightContinuous (c := fun y => θ y * dzCutoff k y j) ((hθ.1.continuous).mul (hDerivContinuous2 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have hIntegrable : Integrable (fun y => (∑ j, α y j * exists_conjugating θ' y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => exists_conjugating θ' y (restrictToVar j) := by
          have := hThetaCutoff.1.continuous_fderiv (by simp); simp only [exists_conjugating]; fun_prop
        have := integrable_mul_of_weighted_sq hOmegaMeas hThetaCutoff.2.1 hThetaCutoff.2.2 (hAlphaMeas j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (hAlphaCoordIntegralFinite j)
          (hc.continuousOn.mul hWeightContinuous) (fun y hy => by simp [exists_conjugating, fderiv_eq_zero_of_not_mem_tsupport hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := integrable_mul_of_weighted_sq hOmegaMeas hThetaCutoff.2.1 hThetaCutoff.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) hTIntegralFinite
          (hThetaCutoff.1.continuous.continuousOn.mul hDoubleWeightContinuous) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, cutoffAlpha k y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, cutoffAlpha k y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(hOutsideSupport k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * exists_conjugating θ' y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - integrand y) := by
            simp_rw [hPointwise]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - integrand y) := by
            rw [integral_sub hIntegrable hBi, integral_sub hTi hBi, hT θ' hThetaCutoff]
        _ = ∫ y in Ω, residual k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [pow_le_slot_degree_two]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(hOutsideSupport k y (hoff y hy)).2.1]
    have hIntegralEqDbar : ∀ θ, isTestFunctionOn Ω θ → ∀ j l, ∫ y, wedgeTerm k j l y * θ y =
        -∫ y, (cutoffAlpha k y l * wirtingerDbar θ y (restrictToVar j) - cutoffAlpha k y j * wirtingerDbar θ y (restrictToVar l)) := by
      intro θ hθ j l
      set θ' : ComplexVec n → ℂ := fun z => (η k z : ℂ) * θ z with hInt2
      have hThetaCutoff : isTestFunctionOn Ω θ' := WirtingerTestFunctionIntegration.test_function_mul_smooth_left hOpen28 (hη k).1.contDiffOn hθ
      have hDiff24 : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have hEtaCastDiff : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, wirtingerDbar θ' y v = η k y * wirtingerDbar θ y v + θ y * wirtingerDbar (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (hEtaCastDiff y) (hDiff24 y)
        simp only [wirtingerDbar, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hDbarComm : ∀ y, α y l * wirtingerDbar θ' y (restrictToVar j) - α y j * wirtingerDbar θ' y (restrictToVar l) =
          (cutoffAlpha k y l * wirtingerDbar θ y (restrictToVar j) - cutoffAlpha k y j * wirtingerDbar θ y (restrictToVar l)) + wedgeTerm k j l y * θ y := by
        intro y; simp only [hdb, hIntegral22, hCoordDef4, hErrorBound6, Pi.smul_apply, smul_eq_mul]; ring
      have hDbarCont : ∀ i, Continuous fun y => wirtingerDbar θ y (restrictToVar i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [wirtingerDbar]; fun_prop
      have hEtaCont : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (hEtaSmooth k).continuous
      have hP1 : ∀ a b, Integrable (fun y => cutoffAlpha k y a * wirtingerDbar θ y (restrictToVar b)) (volume.restrict Ω) := by
        intro a b
        have := integrable_mul_of_weighted_sq hOmegaMeas hθ.2.1 hθ.2.2 (hAlphaMeas a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (hAlphaCoordIntegralFinite a) ((hEtaCont.mul (hDbarCont b)).continuousOn)
          (fun y hy => by simp [wirtingerDbar, fderiv_eq_zero_of_not_mem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * wirtingerDbar θ y (restrictToVar b)) = ((η k y : ℂ) • α y) a * wirtingerDbar θ y (restrictToVar b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have hIntegrableProd : ∀ a b, Integrable (fun y => α y a * dbarCutoff k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := integrable_mul_of_weighted_sq hOmegaMeas hθ.2.1 hθ.2.2 (hAlphaMeas a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (hAlphaCoordIntegralFinite a) (((hDerivEtaContinuous k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (dbarCutoff k y b * θ y) = α y a * dbarCutoff k y b * θ y
        ring
      have hPi : Integrable (fun y => cutoffAlpha k y l * wirtingerDbar θ y (restrictToVar j) - cutoffAlpha k y j * wirtingerDbar θ y (restrictToVar l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => wedgeTerm k j l y * θ y) (volume.restrict Ω) :=
        ((hIntegrableProd l j).sub (hIntegrableProd j l)).congr (ae_of_all _ fun y => by
          show α y l * dbarCutoff k y j * θ y - α y j * dbarCutoff k y l * θ y = (α y l * dbarCutoff k y j - α y j * dbarCutoff k y l) * θ y
          ring)
      have h0 := hS θ' hThetaCutoff j l
      simp_rw [hDbarComm] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, wedgeTerm k j l y * θ y = ∫ y, wedgeTerm k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(hOutsideSupport k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (cutoffAlpha k y l * wirtingerDbar θ y (restrictToVar j) - cutoffAlpha k y j * wirtingerDbar θ y (restrictToVar l)) =
          ∫ y, (cutoffAlpha k y l * wirtingerDbar θ y (restrictToVar j) - cutoffAlpha k y j * wirtingerDbar θ y (restrictToVar l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(hOutsideSupport k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := CompactWeightedLeviEstimate.weighted_levi_le_of_compact_support hW hOpen28 hOmegaAux2 hφ₀ hφ hψ hHessian hC hSetRelation (hη K) hK (cutoffAlpha k) (residual k) (wedgeTerm k)
      (hGeneric _ (hAEMeas2 k) fun y hy => (hOutsideSupport k y (hoff y hy)).1)
      (hGeneric _ (hResidualMeas k) fun y hy => (hOutsideSupport k y (hoff y hy)).2.1)
      (fun j l => hGeneric _ (hWedgeAEStronglyMeasurable k j l) fun y hy => (hOutsideSupport k y (hoff y hy)).2.2 j l)
      (fun y hy => (hOutsideSupport k y hy).1) (fun y hy => (hOutsideSupport k y hy).2.1) (fun y hy j l => (hOutsideSupport k y hy).2.2 j l)
      (hfin k (fun y => normSq2 (cutoffAlpha k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(hOutsideSupport k y hy).1, normSq2])
        (fun y => by unfold normSq2; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCutoffNormLe k y) (Real.exp_pos _).le))
        hAlphaIntegralFinite)
      (hfin k (fun y => ‖residual k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(hOutsideSupport k y hy).2.1]) (fun y => by positivity) (hbt k) hIntegralFinite)
      (fun j l => hfin k (fun y => ‖wedgeTerm k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(hOutsideSupport k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) hIntegralNeTop)
      hIntegralEq hIntegralEqDbar
    have toΩ : ∀ f : ComplexVec n → ENNReal, (∀ y ∉ cutoffSupport, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (hSetRelation h'))).symm
    rw [toΩ _ (fun y hy => by simp [(hOutsideSupport k y hy).1, leviForm2]),
      toΩ _ (fun y hy => by simp [(hOutsideSupport k y hy).2.1])] at key
    have hLintegralEq : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(hOutsideSupport k y hy).2.2 j l])
    simp only [hLintegralEq] at key
    exact key
  have hLintegralLe : ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (cutoffAlpha k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (leviForm2 φ₀ y (cutoffAlpha k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have hAEMeas2 : AEStronglyMeasurable (cutoffAlpha k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (hEtaSmooth k).continuous).aestronglyMeasurable).smul hα
      have := (ae_strongly_measurable_levi_form hOpen28 hOmegaAux2 hAEMeas2).mul (Real.continuous_exp.comp_aestronglyMeasurable hPhiMeas.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (leviForm2 φ₀ y (cutoffAlpha k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem hOmegaMeas fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [hIntegral22, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have hTendstoWeighted : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [hWeightedIntegralEq]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((hResidualMeas k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (hPhiMeas.sub (hPsiMeas.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem hOmegaMeas fun y hy => ?_
      exact hbt k y hy
    · exact hIntegralFinite
    · refine ae_restrict_of_forall_mem hOmegaMeas fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [hStrictAtK, hDef19, exists_conjugating, hk.1, hk.2]
  have hTendstoEntries : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (normSq2 (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable hPhiMeas.neg)
      · exact (hAlphaMeas l).mul (hDerivEtaContinuous k j).aestronglyMeasurable
      · exact (hAlphaMeas j).mul (hDerivEtaContinuous k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem hOmegaMeas fun y hy => ?_
      exact hbg k j l y hy
    · exact hIntegralNeTop
    · refine ae_restrict_of_forall_mem hOmegaMeas fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [hCoordDef4, hErrorBound6, wirtingerDbar, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul hTendstoWeighted (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => hTendstoEntries j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := hLintegralLe
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖residual k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖wedgeTerm k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end ArithmeticCore.Hyperbolic2.CutoffWeightedLeviEstimate
