/- Reading edition
Uses a smooth cutoff equal to one near the twist support to transfer the whole space
weighted integral estimate to open subsets.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace localize_twisted_estimate

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn isPseudoconvexDomain)

theorem exists_smooth_cutoff_of_compact_subset_open {n : ℕ} {K O : Set (ComplexVec n)} (hK : IsCompact K) (hO : IsOpen O) (hKSubO : K ⊆ O) :
    ∃ ζ : ComplexVec n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, hThickSub⟩ := hK.exists_cthickening_subset_open hO hKSubO
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, hTsuppSub, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ComplexVec n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (hTsuppSub x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans hThickSub, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem wirtinger_derivs_zero_of_local_const {n : ℕ} {g : ComplexVec n → ℂ} {y : ComplexVec n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : ComplexVec n) : exists_conjugating g y v = 0 ∧ wirtingerDbar g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [Hyperbolic2.exists_conjugating, Hyperbolic2.wirtingerDbar, hf]

theorem wirtinger_derivs_continuous_compact (hF : FirstOrderComplexCalculus) {n : ℕ} {g : ComplexVec n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgCompact : HasCompactSupport g) (v : ComplexVec n) :
    Continuous (fun y => exists_conjugating g y v) ∧ HasCompactSupport (fun y => exists_conjugating g y v) ∧
      Continuous (fun y => wirtingerDbar g y v) ∧ HasCompactSupport (fun y => wirtingerDbar g y v) := by
  have hs : ∀ y, y ∉ tsupport g → exists_conjugating g y v = 0 ∧ wirtingerDbar g y v = 0 := fun y hy =>
    wirtinger_derivs_zero_of_local_const ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    hgCompact.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    hgCompact.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem integrable_mul_of_mem_lp_compact_support {n : ℕ} {f g : ComplexVec n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgCompact : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport hgCompact (p := 2))

theorem memLp_continuous_compact_mul {n : ℕ} {f g : ComplexVec n → ℂ} (hg : Continuous g) (hgCompact : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport hgCompact volume).fun_mul hf

theorem local_twisted_integral_estimate (point_bound_inputs : GaloisBasis) (hW : WholeSpaceTwistedEstimate) : OpenSetTwistedEstimate := by
  intro n O φ τ α b hO hφ hτ hα hb hExtraHyp hSolution
  obtain ⟨hTauLe, hTauAux, hTsuppSubO, hTauNonneg⟩ := hτ
  obtain ⟨ζ, hZetaSmooth2, hZetaBounds, hTsuppZeta, hζ1⟩ := exists_smooth_cutoff_of_compact_subset_open hTauAux hO hTsuppSubO
  obtain ⟨ζ', hZetaPSmooth, hZetaSmooth, hZetaCompact, hZetaOneNear⟩ := exists_smooth_cutoff_of_compact_subset_open hZetaBounds hO hTsuppZeta
  have hF := point_bound_inputs.first
  have hS := point_bound_inputs.second
  set zetaComplex : ComplexVec n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with hComplexCutoffDef
  have hComplexSmooth : ContDiff ℝ ∞ zetaComplex := Complex.ofRealCLM.contDiff.comp hZetaSmooth2
  have hComplexCompact : HasCompactSupport zetaComplex := hZetaBounds.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, exists_conjugating zetaComplex y v = 0 ∧ wirtingerDbar zetaComplex y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => wirtinger_derivs_zero_of_local_const (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [hComplexCutoffDef, hz]) v⟩
  have hZetaOneOnSupp : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, exists_conjugating zetaComplex y v = 0 ∧ wirtingerDbar zetaComplex y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => wirtinger_derivs_zero_of_local_const (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [hComplexCutoffDef, hz]) v⟩
  set phiCut : ComplexVec n → ℝ := fun y => ζ' y * φ y with hPhiCutDef
  have hφt : ContDiff ℝ ∞ phiCut := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact hZetaPSmooth.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : phiCut =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (hZetaCompact h)).mono fun z hz => by
          simp [hPhiCutDef, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hPhiCutEq : ∀ y ∈ tsupport ζ, phiCut =ᶠ[𝓝 y] φ := fun y hy =>
    (hZetaOneNear y hy).mono fun z hz => by simp [hPhiCutDef, hz]
  set alphaIndicator := O.indicator α with hAlphaIndicatorDef
  set alphaIndicator2 := O.indicator b with hBIndicatorDef
  have hIndicatorL2 : MemLp alphaIndicator 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp alphaIndicator2 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have hAlphaIndicatorLp : ∀ j, MemLp (fun y => alphaIndicator y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hIndicatorL2
  set c : Fin n → ComplexVec n → ℂ := fun j y => (Real.exp (-phiCut y) : ℂ) * exists_conjugating zetaComplex y (restrictToVar j) with hcDef
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := wirtinger_derivs_continuous_compact hF hComplexSmooth hComplexCompact (restrictToVar j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set alphaCut : ComplexVec n → ComplexVec n := fun y => zetaComplex y • alphaIndicator y with hAlphaCutDef
  set combinedForm : ComplexVec n → ℂ := fun y => zetaComplex y * alphaIndicator2 y + ∑ j, c j y * alphaIndicator y j with hSumDef4
  set γ : Fin n → Fin n → ComplexVec n → ℂ :=
    fun j k y => wirtingerDbar zetaComplex y (restrictToVar j) * alphaIndicator y k - wirtingerDbar zetaComplex y (restrictToVar k) * alphaIndicator y j with hGamma8
  have hαt : MemLp alphaCut 2 := (hComplexSmooth.continuous.memLp_top_of_hasCompactSupport hComplexCompact volume).smul hIndicatorL2
  have hAlphaCutLp : ∀ j, MemLp (fun y => alphaCut y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp combinedForm 2 := (memLp_continuous_compact_mul hComplexSmooth.continuous hComplexCompact hbO).add
    (memLp_finsetSum _ fun j _ => memLp_continuous_compact_mul (hc j).1 (hc j).2 (hAlphaIndicatorLp j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := wirtinger_derivs_continuous_compact hF hComplexSmooth hComplexCompact (restrictToVar j)
    obtain ⟨-, -, hjContinuous, hjCompact⟩ := wirtinger_derivs_continuous_compact hF hComplexSmooth hComplexCompact (restrictToVar k)
    exact (memLp_continuous_compact_mul hj1 hj2 (hAlphaIndicatorLp k)).sub (memLp_continuous_compact_mul hjContinuous hjCompact (hAlphaIndicatorLp j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := hZetaBounds.isBounded.subset_closedBall 0
  have hOutsideSupport : ∀ y : ComplexVec n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hComplexSupport : tsupport zetaComplex ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have hAlphaCutWeak : HasWeakDbarForm univ alphaCut γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : ComplexVec n → ℂ := fun z => θ z * zetaComplex z with hPsiDef
    have hψ : isTestFunctionOn O ψ :=
      (hS.parts n O θ zetaComplex (restrictToVar j) hO hθ.1.contDiffOn ⟨hComplexSmooth, hComplexCompact, hComplexSupport.trans hTsuppZeta⟩).1
    have hc0 := hExtraHyp ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, wirtingerDbar ψ y v = θ y * wirtingerDbar zetaComplex y v + wirtingerDbar θ y v * zetaComplex y := fun y v =>
      (hF.ring n θ zetaComplex y v (hθ.1.differentiable (by simp) y)
        (hComplexSmooth.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * wirtingerDbar ψ y (restrictToVar j) - α y j * wirtingerDbar ψ y (restrictToVar k)) y
        = γ j k y * θ y + (alphaCut y k * wirtingerDbar θ y (restrictToVar j) - alphaCut y j * wirtingerDbar θ y (restrictToVar k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [hGamma8, hAlphaCutDef, hAlphaIndicatorDef, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [hGamma8, hAlphaCutDef, hAlphaIndicatorDef, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := integrable_mul_of_mem_lp_compact_support (hγ j k) hθ.1.continuous hθ.2.1
    have hIntegrableCross : Integrable (fun y => alphaCut y k * wirtingerDbar θ y (restrictToVar j) - alphaCut y j * wirtingerDbar θ y (restrictToVar k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := wirtinger_derivs_continuous_compact hF hθ.1 hθ.2.1 (restrictToVar j)
      obtain ⟨-, -, hjContinuous, hjCompact⟩ := wirtinger_derivs_continuous_compact hF hθ.1 hθ.2.1 (restrictToVar k)
      exact (integrable_mul_of_mem_lp_compact_support (hAlphaCutLp k) hj1 hj2).sub (integrable_mul_of_mem_lp_compact_support (hAlphaCutLp j) hjContinuous hjCompact)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 hIntegrableCross] at hc0
    linear_combination hc0
  have hWeakSol : HasWeakComplexDivergence2 univ (fun y => Real.exp (-phiCut y) • alphaCut y) combinedForm := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : ComplexVec n → ℂ := fun z => θ z * zetaComplex z with hPsiDef
    have hψ : isTestFunctionOn O ψ :=
      (hS.parts n O θ zetaComplex 0 hO hθ.1.contDiffOn ⟨hComplexSmooth, hComplexCompact, hComplexSupport.trans hTsuppZeta⟩).1
    have hSolPsi := hSolution ψ hψ
    have hdψ : ∀ y v, exists_conjugating ψ y v = θ y * exists_conjugating zetaComplex y v + exists_conjugating θ y v * zetaComplex y := fun y v =>
      (hF.ring n θ zetaComplex y v (hθ.1.differentiable (by simp) y)
        (hComplexSmooth.differentiable (by simp) y)).2.2.2.2.1
    set S : ComplexVec n → ℂ := fun y => ∑ j, alphaIndicator y j * (c j y * θ y) with hSDef
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = alphaIndicator2 y * (zetaComplex y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, hBIndicatorDef, indicator_of_mem hy, hPsiDef]
        ring
      · rw [indicator_of_notMem hy, hBIndicatorDef, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * exists_conjugating ψ y (restrictToVar j)) y
        = (∑ j, (Real.exp (-phiCut y) • alphaCut y) j * exists_conjugating θ y (restrictToVar j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : phiCut y = φ y := (hPhiCutEq y hz).self_of_nhds
          simp only [hSDef, hcDef, hAlphaCutDef, hAlphaIndicatorDef, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : zetaComplex y = 0 := by simp [hComplexCutoffDef, h1]
          simp only [hSDef, hcDef, hAlphaCutDef, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [hSDef, hAlphaCutDef, hAlphaIndicatorDef, indicator_of_notMem hy]
    have hProductSplit : ∀ y, combinedForm y * θ y = alphaIndicator2 y * (zetaComplex y * θ y) + S y := by
      intro y
      simp only [hSumDef4, hSDef, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hIntegrableProd : Integrable (fun y => alphaIndicator2 y * (zetaComplex y * θ y)) :=
      integrable_mul_of_mem_lp_compact_support hbO (hComplexSmooth.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have hIntegrableS : Integrable S := integrable_finsetSum _ fun j _ =>
      integrable_mul_of_mem_lp_compact_support (hAlphaIndicatorLp j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have hIntegrableSum : Integrable (fun y => ∑ j, (Real.exp (-phiCut y) • alphaCut y) j * exists_conjugating θ y (restrictToVar j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := wirtinger_derivs_continuous_compact hF hθ.1 hθ.2.1 (restrictToVar j)
        have hg : Continuous (fun y => ((Real.exp (-phiCut y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (integrable_mul_of_mem_lp_compact_support (g := fun y => ((Real.exp (-phiCut y) : ℝ) : ℂ) * exists_conjugating θ y (restrictToVar j)) (hAlphaCutLp j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [hProductSplit]
    rw [integral_add hIntegrableProd hIntegrableS]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at hSolPsi
    simp only [hP, hQ] at hSolPsi
    rw [integral_add hIntegrableSum hIntegrableS] at hSolPsi
    linear_combination hSolPsi
  have hVanishOutside : ∀ y, R < ‖y‖ → alphaCut y = 0 ∧ combinedForm y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (hOutsideSupport y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [hAlphaCutDef, hComplexCutoffDef, h.1]
    · have h3 : zetaComplex y = 0 := by simp [hComplexCutoffDef, h.1]
      simp only [hSumDef4, hcDef,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [hGamma8, (h.2 _).2]
  have hGammaZero : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := hZetaOneOnSupp y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [hGamma8, (h.2 _).2]
  have hW' := hW n phiCut τ alphaCut combinedForm γ R hφt hTauLe hTauNonneg hαt hbt hγ hVanishOutside hGammaZero hAlphaCutWeak hWeakSol
  have heq : ∀ y, twistedLeviForm τ phiCut y (alphaCut y) (combinedForm y) = twistedLeviForm τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := hZetaOneOnSupp y hy
      have hyO : y ∈ O := hTsuppSubO hy
      have ha : alphaCut y = α y := by simp [hAlphaCutDef, hComplexCutoffDef, h1, hAlphaIndicatorDef, indicator_of_mem hyO]
      have hb' : combinedForm y = b y := by
        have h3 : zetaComplex y = 1 := by simp [hComplexCutoffDef, h1]
        simp only [hSumDef4, hcDef, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, hBIndicatorDef, indicator_of_mem hyO]
      rw [ha, hb']
      have hyTsupp : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.slopeCompat n τ τ phiCut φ y (α y) (b y)).1 EventuallyEq.rfl (hPhiCutEq y hyTsupp)
    · rw [(hS.slopeCompat n τ τ phiCut phiCut y (alphaCut y) (combinedForm y)).2 hy,
        (hS.slopeCompat n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, twistedLeviForm τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.slopeCompat n τ τ φ φ y (α y) (b y)).2 fun h => hy (hTsuppSubO h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end localize_twisted_estimate


theorem localize_twisted_estimate : LocalizeTwistedEstimate := by
  exact ArithmeticCore.MilnorWood2.TensorValuationExtension.localize_twisted_estimate.local_twisted_integral_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
