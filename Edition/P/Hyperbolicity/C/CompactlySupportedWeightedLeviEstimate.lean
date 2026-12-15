/- Reading edition
Combines smooth cutoffs, complex derivative identities and integrability estimates to
bound a weighted Levi integral by weighted squared norms of the auxiliary data.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace ArithmeticCore.Hyperbolic2.CompactWeightedLeviEstimate

variable {n : ℕ}

private lemma contDiff_mul_of_tsupport_subset {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {u θ : ComplexVec n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (hOpen28.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma levi_form_congr_of_eventually_eq7 {f g : ComplexVec n → ℝ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    leviForm2 f y v = leviForm2 g y v := by
  unfold leviForm2
  rw [h.fderiv.fderiv_eq]

private lemma complex_deriv_congr_of_eventually_eq2 {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    exists_conjugating f y v = exists_conjugating g y v := by
  unfold exists_conjugating
  rw [h.fderiv_eq]

private lemma bar_deriv_congr_of_eventually_eq {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    wirtingerDbar f y v = wirtingerDbar g y v := by
  unfold wirtingerDbar
  rw [h.fderiv_eq]

private def complexDifferential (u : ComplexVec n → ℝ) (y v : ComplexVec n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma partial_coe_real_eq {u : ComplexVec n → ℝ} {y : ComplexVec n} (hu : DifferentiableAt ℝ u y) (v : ComplexVec n) :
    exists_conjugating (fun z => (u z : ℂ)) y v = complexDifferential u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [exists_conjugating, complexDifferential, this]

private lemma complex_deriv_mul {f g : ComplexVec n → ℂ} {y : ComplexVec n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : ComplexVec n) :
    exists_conjugating (fun z => f z * g z) y v = exists_conjugating f y v * g y + f y * exists_conjugating g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [exists_conjugating, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma partial_exp_real {u : ComplexVec n → ℝ} {y : ComplexVec n} (hu : DifferentiableAt ℝ u y) (v : ComplexVec n) :
    exists_conjugating (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * complexDifferential u y v := by
  rw [partial_coe_real_eq (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [complexDifferential, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma realPartial_sub {u w : ComplexVec n → ℝ} {y : ComplexVec n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : ComplexVec n) : complexDifferential (fun z => u z - w z) y v = complexDifferential u y v - complexDifferential w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [complexDifferential, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma mem_lp_two_of_lintegral_norm_sq_lt_top {f : ComplexVec n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_of_nonneg_lintegral_lt_top {f : ComplexVec n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_mul_compactSupport_of_L2 {f g : ComplexVec n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma sq_norm_le_norm_sq2 (v : ComplexVec n) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := by gcongr
    _ = normSq2 v := Real.sq_sqrt h0

private lemma abs_levi_form_le_fderiv_norm_mul_norm_sq (f : ComplexVec n → ℝ) (y v : ComplexVec n) :
    |leviForm2 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * normSq2 v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := sq_norm_le_norm_sq2 v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold leviForm2
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma levi_form_zero (f : ComplexVec n → ℝ) (y : ComplexVec n) : leviForm2 f y 0 = 0 := by
  simp [leviForm2]

private lemma continuous_realPartial {u : ComplexVec n → ℝ} (hu : ContDiff ℝ ∞ u) (v : ComplexVec n) :
    Continuous fun y => complexDifferential u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma continuous_partial {θ : ComplexVec n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : ComplexVec n) :
    Continuous fun y => exists_conjugating θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma hasCompactSupport_partial {θ : ComplexVec n → ℂ} (hθ : HasCompactSupport θ) (v : ComplexVec n) :
    HasCompactSupport fun y => exists_conjugating θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : ComplexVec n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma continuous_levi {u : ComplexVec n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : ComplexVec n × ComplexVec n => leviForm2 u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold leviForm2
  have a : Continuous fun p : ComplexVec n × ComplexVec n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : ComplexVec n × ComplexVec n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma continuous_norm_sq2 : Continuous (normSq2 : ComplexVec n → ℝ) := by
  unfold normSq2
  fun_prop

private lemma norm_sum_mul_sq_le_norm_sq_mul_norm_sq (a b : ComplexVec n) : ‖∑ j, a j * b j‖ ^ 2 ≤ normSq2 a * normSq2 b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = normSq2 a * normSq2 b := rfl

theorem weighted_levi_le_of_compact_support (hW : weakHormanderBasicEstimate) {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω)
    {φ₀ φ ψ : ComplexVec n → ℝ} (hOmegaAux2 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ leviForm2 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hHessian : ∀ y ∈ Ω, ∀ v, leviForm2 φ₀ y v + 2 * normSq2 (fun j => exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j)) * normSq2 v ≤
      leviForm2 φ y v)
    {C : Set (ComplexVec n)} (hC : IsCompact C) (hSetRelation : C ⊆ Ω)
    {χ : ComplexVec n → ℝ} (hχ : isTestFunctionOn Ω fun z => (χ z : ℂ)) (hChiEqOne : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : ComplexVec n → ComplexVec n) (t : ComplexVec n → ℂ) (γ : Fin n → Fin n → ComplexVec n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (hAlphaEq5 : ∀ y ∉ C, α y = 0) (htZero7 : ∀ y ∉ C, t y = 0) (hGammaCast2 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (hMassFin : ∫⁻ y, ENNReal.ofReal (normSq2 (α y)) < ⊤) (hMassFinT : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (hSqIntegrable2 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, isTestFunctionOn Ω θ → ∫ y, (∑ j, α y j * exists_conjugating θ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, isTestFunctionOn Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k))) :
    ∫⁻ y, ENNReal.ofReal (leviForm2 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, hChiCompact, hChiRange⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have hChiSmooth : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have hSuppChi : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using hChiRange
  set phiCut : ComplexVec n → ℝ := fun y => φ y * χ y with hφt
  set psiChi : ComplexVec n → ℝ := fun y => ψ y * χ y with hAlgebraMapEq
  have hPhiSmooth2 : ContDiff ℝ ∞ phiCut := contDiff_mul_of_tsupport_subset hOpen28 hφ hChiSmooth hSuppChi
  have hPsiSmooth2 : ContDiff ℝ ∞ psiChi := contDiff_mul_of_tsupport_subset hOpen28 hψ hChiSmooth hSuppChi
  have hPhiCutDiff : ∀ y, DifferentiableAt ℝ phiCut y := fun y => (hPhiSmooth2.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ psiChi y := fun y => (hPsiSmooth2.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => hChiEqOne.filter_mono (nhds_le_nhdsSet hy)
  have hPhiCutEqNear : ∀ y ∈ C, phiCut =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have hPsiChiEqNear : ∀ y ∈ C, psiChi =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hAlgebraMapEq, hz]
  have hPhiCutEq : ∀ y ∈ C, phiCut y = φ y := fun y hy => (hPhiCutEqNear y hy).eq_of_nhds
  have hPsiChiEq : ∀ y ∈ C, psiChi y = ψ y := fun y hy => (hPsiChiEqNear y hy).eq_of_nhds
  set d : Fin n → ComplexVec n → ℂ := fun j y => complexDifferential phiCut y (restrictToVar j) - complexDifferential psiChi y (restrictToVar j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (continuous_realPartial hPhiSmooth2 (restrictToVar j)).sub (continuous_realPartial hPsiSmooth2 (restrictToVar j))
  set β : ComplexVec n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (psiChi y) : ℂ) with hβ
  have hBoundedOnC : ∀ f : ComplexVec n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have hAlphaMeas : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have hCoordSqLe : ∀ (v : ComplexVec n) j, ‖v j‖ ^ 2 ≤ normSq2 v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have hNormSqNonneg : ∀ v : ComplexVec n, 0 ≤ normSq2 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hAlphaMemLp : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    mem_lp_two_of_lintegral_norm_sq_lt_top (hAlphaMeas j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hCoordSqLe (α y) j)) hMassFin)
  have hmt : MemLp t 2 := mem_lp_two_of_lintegral_norm_sq_lt_top ht hMassFinT
  have hGammaL2 : ∀ j k, MemLp (γ j k) 2 := fun j k => mem_lp_two_of_lintegral_norm_sq_lt_top (hγ j k) (hSqIntegrable2 j k)
  have hAlphaSqInt : Integrable fun y => normSq2 (α y) :=
    integrable_of_nonneg_lintegral_lt_top (continuous_norm_sq2.comp_aestronglyMeasurable hα) (fun y => hNormSqNonneg _) hMassFin
  have hTSqInt : Integrable fun y => ‖t y‖ ^ 2 :=
    integrable_of_nonneg_lintegral_lt_top (ht.norm.pow 2) (fun y => by positivity) hMassFinT
  have hGammaAux4 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrable_of_nonneg_lintegral_lt_top ((hγ j k).norm.pow 2) (fun y => by positivity) (hSqIntegrable2 j k)
  obtain ⟨dBound, hDBound⟩ := hBoundedOnC (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨expBound, hExpBound⟩ := hBoundedOnC (fun y => Real.exp (psiChi y)) (Real.continuous_exp.comp hPsiSmooth2.continuous)
  set M' : ℝ := max (max dBound expBound) 0 with hM'
  have hBetaBound : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (psiChi y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := hDBound y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : dBound ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hExpLe : Real.exp (psiChi y) ≤ M' := by
        have := hExpBound y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (psiChi y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, hAlphaEq5 y hy, htZero7 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have hBetaMeas : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (hAlphaMeas j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp hPsiSmooth2.continuous)).aestronglyMeasurable
  have hBetaMemLp : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (hAlphaMemLp j).norm).add hmt.norm).const_mul M'
    refine hg.of_le hBetaMeas (Eventually.of_forall fun y => (hBetaBound y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy hyC => by
    have := hR hyC
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (phiCut y - psiChi y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((hPhiSmooth2.sub hPsiSmooth2).exp)
    simpa [Function.comp_def] using this
  have hWeakDiv : ∀ θ, isTestFunctionOn univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * exists_conjugating θ y (restrictToVar j) := by
    intro θ hθ
    obtain ⟨hθs, hThetaDiff7, -⟩ := hθ
    set ϑ : ComplexVec n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (phiCut y - psiChi y) : ℂ)) with hMem120
    have hTestFn : isTestFunctionOn Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), hChiCompact.mul_right, (tsupport_mul_subset_left).trans hChiRange⟩
    have hSumDzEq : ∀ y, (∑ j, α y j * exists_conjugating ϑ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * exists_conjugating θ y (restrictToVar j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have hLocalEq6 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (phiCut z - psiChi z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [hMem120, hz]
        have hThetaDiff : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have hExpDiff : DifferentiableAt ℝ (fun z => (Real.exp (phiCut z - psiChi z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have hDzProduct : ∀ j, exists_conjugating ϑ y (restrictToVar j) = exists_conjugating θ y (restrictToVar j) * (Real.exp (phiCut y - psiChi y) : ℂ) +
            θ y * ((Real.exp (phiCut y - psiChi y) : ℂ) * d j y) := by
          intro j
          rw [complex_deriv_congr_of_eventually_eq2 hLocalEq6, complex_deriv_mul hThetaDiff hExpDiff,
            partial_exp_real (u := fun z => phiCut z - psiChi z) ((hPhiCutDiff y).sub (hdψ y)), realPartial_sub (hPhiCutDiff y) (hdψ y)]
        have hExpCancel : (Real.exp (phiCut y - psiChi y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, hPhiCutEq y hy, hPsiChiEq y hy]
          simp
        simp only [hDzProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * exists_conjugating θ y (restrictToVar j) + θ y * (α y j * d j y)) * hExpCancel
      · simp [hAlphaEq5 y hy]
    have hWeightRewrite : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (psiChi y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (phiCut y - psiChi y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (psiChi y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, hPhiCutEq y hy, hPsiChiEq y hy]
          congr 2
          ring
        simp only [hMem120, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [htZero7 y hy]
    have key : ∫ y, (∑ j, α y j * exists_conjugating θ y (restrictToVar j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (psiChi y) : ℂ) := by
      have := hT ϑ hTestFn
      rwa [integral_congr_ae (Eventually.of_forall hSumDzEq), integral_congr_ae (Eventually.of_forall hWeightRewrite)] at this
    have hSumDzInt : Integrable fun y => ∑ j, α y j * exists_conjugating θ y (restrictToVar j) :=
      integrable_finsetSum _ fun j _ =>
        integrable_mul_compactSupport_of_L2 (hAlphaMemLp j) (continuous_partial hθs _) (hasCompactSupport_partial hThetaDiff7 _)
    have hThetaSumInt : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrable_mul_compactSupport_of_L2 (hAlphaMemLp j) (hθs.continuous.mul (hdc j)) hThetaDiff7.mul_right
    have hTThetaInt : Integrable fun y => t y * θ y * (Real.exp (psiChi y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (psiChi y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (psiChi y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrable_mul_compactSupport_of_L2 hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp hPsiSmooth2.continuous)))
        hThetaDiff7.mul_right
    have hRevMul : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (psiChi y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [hRevMul, integral_sub hThetaSumInt hTThetaInt, ← key, integral_add hSumDzInt hThetaSumInt]
    ring
  have hWeakGamma : ∀ θ, isTestFunctionOn univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k)) := by
    intro θ hθ j k
    obtain ⟨hθs, hThetaDiff7, -⟩ := hθ
    set ϑ : ComplexVec n → ℂ := fun y => (χ y : ℂ) * θ y with hMem120
    have hTestFn : isTestFunctionOn Ω ϑ := ⟨hχs.mul hθs, hChiCompact.mul_right, (tsupport_mul_subset_left).trans hChiRange⟩
    have hGammaEq11 : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [hMem120, (hloc y hy).self_of_nhds]
      · simp [hGammaCast2 y hy]
    have hIdentity15 : ∀ y, α y k * wirtingerDbar ϑ y (restrictToVar j) - α y j * wirtingerDbar ϑ y (restrictToVar k) =
        α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k) := by
      intro y
      by_cases hy : y ∈ C
      · have hLocalEq6 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [hMem120, hz]
        rw [bar_deriv_congr_of_eventually_eq hLocalEq6, bar_deriv_congr_of_eventually_eq hLocalEq6]
      · simp [hAlphaEq5 y hy]
    have := hS ϑ hTestFn j k
    rwa [integral_congr_ae (Eventually.of_forall hGammaEq11), integral_congr_ae (Eventually.of_forall hIdentity15)] at this
  have hEstimate := hW n phiCut (fun j y => α y j) β γ R hPhiSmooth2 hAlphaMemLp hBetaMemLp hGammaL2
    (fun y hy => ⟨by simp [hβ, hAlphaEq5 y (hout y hy), htZero7 y (hout y hy)],
      fun j => ⟨by simp [hAlphaEq5 y (hout y hy)], fun k => hGammaCast2 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨hWeakDiv θ hθ, hWeakGamma θ hθ⟩)
  set e : ComplexVec n → ℝ := fun y => Real.exp (-phiCut y) with he
  have hEContinuous : Continuous e := Real.continuous_exp.comp hPhiSmooth2.continuous.neg
  set gradPsiWeight : ComplexVec n → ℝ := fun y => 2 * normSq2 (fun j => complexDifferential psiChi y (restrictToVar j)) * e y with hFa
  have hQContinuous : Continuous gradPsiWeight :=
    (continuous_const.mul (continuous_norm_sq2.comp (continuous_pi fun j => continuous_realPartial hPsiSmooth2 (restrictToVar j)))).mul hEContinuous
  set weightExp : ComplexVec n → ℝ := fun y => Real.exp (-(phiCut y - 2 * psiChi y)) with hFBound2
  have hWeightCont : Continuous weightExp :=
    Real.continuous_exp.comp ((hPhiSmooth2.continuous.sub (continuous_const.mul hPsiSmooth2.continuous)).neg)
  set S : ComplexVec n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hGammaAux4 j k).div_const 2
  have hDomInt : ∀ (F g : ComplexVec n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 hgIntegrable
    obtain ⟨M, hM⟩ := hBoundedOnC F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [hgIntegrable y hy]
  have hAlphaZero : ∀ y ∉ C, normSq2 (α y) = 0 := fun y hy => by simp [hAlphaEq5 y hy, normSq2]
  have hQAlphaInt : Integrable fun y => gradPsiWeight y * normSq2 (α y) :=
    hDomInt gradPsiWeight _ hQContinuous hAlphaSqInt (fun y => hNormSqNonneg _) hAlphaZero
  have hIntWT : Integrable fun y => weightExp y * ‖t y‖ ^ 2 :=
    hDomInt weightExp _ hWeightCont hTSqInt (fun y => by positivity) (fun y hy => by simp [htZero7 y hy])
  have integralPowerSeries : Integrable fun y => e y * S y :=
    hDomInt e S hEContinuous hIS hS0 (fun y hy => by simp [hS', hGammaCast2 y hy])
  have hPhiCutHessCont : Continuous (fderiv ℝ (fderiv ℝ phiCut)) :=
    (hPhiSmooth2.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have hIntPair2 : Integrable fun y => leviForm2 phiCut y (α y) * e y := by
    have hb := hDomInt (fun y => ‖fderiv ℝ (fderiv ℝ phiCut) y‖ * e y / 2) _ ((hPhiCutHessCont.norm.mul hEContinuous).div_const 2)
      hAlphaSqInt (fun y => hNormSqNonneg _) hAlphaZero
    refine Integrable.mono' hb (((continuous_levi hPhiSmooth2).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul hEContinuous.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := abs_levi_form_le_fderiv_norm_mul_norm_sq phiCut y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |leviForm2 phiCut y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ phiCut) y‖ * normSq2 (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ phiCut) y‖ * e y / 2 * normSq2 (α y) := by ring
  have hGammaEq11 : ∀ y, (‖β y - ∑ j, exists_conjugating (fun z => (phiCut z : ℂ)) y (restrictToVar j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-phiCut y) ≤
      gradPsiWeight y * normSq2 (α y) + 2 * (weightExp y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have hDerivEq3 : ∀ j, exists_conjugating (fun z => (phiCut z : ℂ)) y (restrictToVar j) = complexDifferential phiCut y (restrictToVar j) := fun j =>
        partial_coe_real_eq (hPhiCutDiff y) _
      set a : ℂ := ∑ j, α y j * complexDifferential psiChi y (restrictToVar j) with ha
      set b : ℂ := t y * (Real.exp (psiChi y) : ℂ) with hb
      have hx : β y - ∑ j, exists_conjugating (fun z => (phiCut z : ℂ)) y (restrictToVar j) * α y j = -(a + b) := by
        have h1 : ∑ j, complexDifferential phiCut y (restrictToVar j) * α y j = ∑ j, α y j * complexDifferential phiCut y (restrictToVar j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, hDerivEq3, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ normSq2 (α y) * normSq2 (fun j => complexDifferential psiChi y (restrictToVar j)) :=
        norm_sum_mul_sq_le_norm_sq_mul_norm_sq (α y) (fun j => complexDifferential psiChi y (restrictToVar j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (psiChi y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have hWeightEq : weightExp y = Real.exp (psiChi y) ^ 2 * e y := by
        simp only [hFBound2, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, hWeightEq]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (normSq2 (α y) * normSq2 (fun j => complexDifferential psiChi y (restrictToVar j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (psiChi y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (psiChi y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-phiCut y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have hBetaZero : β y = 0 := by simp [hβ, hAlphaEq5 y hy, htZero7 y hy]
      simp [hBetaZero, hAlphaEq5 y hy, htZero7 y hy, normSq2, hS', he, hGammaCast2 y hy]
  have hIdentity15 : ∀ y, leviForm2 φ₀ y (α y) * Real.exp (-φ y) + gradPsiWeight y * normSq2 (α y) ≤ leviForm2 phiCut y (α y) * e y ∧
      0 ≤ leviForm2 φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : leviForm2 phiCut y (α y) = leviForm2 φ y (α y) := levi_form_congr_of_eventually_eq7 (hPhiCutEqNear y hy) _
      have hr : (fun j => complexDifferential psiChi y (restrictToVar j)) = fun j => exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j) := by
        funext j
        rw [← partial_coe_real_eq (hdψ y)]
        exact complex_deriv_congr_of_eventually_eq2 (by filter_upwards [hPsiChiEqNear y hy] with z hz; simp [hz]) _
      have h1 := hHessian y (hSetRelation hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (hSetRelation hy) _) hE.le⟩
      simp only [hFa, he, hl, hPhiCutEq y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [hAlphaEq5 y hy]
      simp [levi_form_zero, normSq2]
  have hW' : ∫ y, leviForm2 phiCut y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, exists_conjugating (fun z => (phiCut z : ℂ)) y (restrictToVar j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-phiCut y) := hEstimate
  have IR : Integrable fun y => gradPsiWeight y * normSq2 (α y) + 2 * (weightExp y * ‖t y‖ ^ 2) + e y * S y :=
    (hQAlphaInt.add (hIntWT.const_mul 2)).add integralPowerSeries
  have h2 : ∫ y, (‖β y - ∑ j, exists_conjugating (fun z => (phiCut z : ℂ)) y (restrictToVar j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-phiCut y) ≤
      ∫ y, (gradPsiWeight y * normSq2 (α y) + 2 * (weightExp y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall hGammaEq11)
  have h3 : ∫ y, (leviForm2 phiCut y (α y) * e y - gradPsiWeight y * normSq2 (α y)) ≤
      2 * (∫ y, weightExp y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub hIntPair2 hQAlphaInt]
    have hIntSum : Integrable fun y => gradPsiWeight y * normSq2 (α y) + 2 * (weightExp y * ‖t y‖ ^ 2) := hQAlphaInt.add (hIntWT.const_mul 2)
    have hIntTwo2 : Integrable fun y => 2 * (weightExp y * ‖t y‖ ^ 2) := hIntWT.const_mul 2
    have hIntegralSplit : ∫ y, (gradPsiWeight y * normSq2 (α y) + 2 * (weightExp y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, gradPsiWeight y * normSq2 (α y)) + 2 * (∫ y, weightExp y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add hIntSum integralPowerSeries, integral_add hQAlphaInt hIntTwo2, integral_const_mul]
    have := hW'.trans (h2.trans hIntegralSplit.le)
    linarith
  have hLeviLower : ∀ y, 0 ≤ leviForm2 phiCut y (α y) * e y - gradPsiWeight y * normSq2 (α y) := fun y => by
    linarith [(hIdentity15 y).1, (hIdentity15 y).2]
  have hTLintegral : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, weightExp y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hIntWT (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [hFBound2, hPhiCutEq y hy, hPsiChiEq y hy]
      ring_nf
    · simp [htZero7 y hy]
  have hGammaLintegral : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal integralPowerSeries (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul hEContinuous.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, hPhiCutEq y hy]
      · simp [hGammaCast2 y hy j k]
    simp_rw [hc]
    have hESOfReal : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr hESOfReal, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have hWeightTNonneg : 0 ≤ ∫ y, weightExp y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have hESNonneg : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (leviForm2 φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (leviForm2 phiCut y (α y) * e y - gradPsiWeight y * normSq2 (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(hIdentity15 y).1])
    _ = ENNReal.ofReal (∫ y, (leviForm2 phiCut y (α y) * e y - gradPsiWeight y * normSq2 (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (hIntPair2.sub hQAlphaInt) (Eventually.of_forall hLeviLower)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, weightExp y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, weightExp y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) hESNonneg, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [hTLintegral, hGammaLintegral]

end ArithmeticCore.Hyperbolic2.CompactWeightedLeviEstimate
