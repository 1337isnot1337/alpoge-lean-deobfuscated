/- Reading edition
Proves auxiliary real inequalities and shows that local sections, closedness, weak
equations and smoothness on a cover survive restriction to a smaller base, then assembles
a weighted estimate from several inputs.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace restricted_l2_estimate_assembly

open MeasureTheory Set Filter Topology
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating)

theorem sq_le_mul_of_forall_weighted_bound {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem le_of_forall_small_eps_add {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem realDel_congr_of_eventuallyEq {n : ℕ} {f g : ComplexVec n → ℝ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    realWirtingerDeriv f y v = realWirtingerDeriv g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [realWirtingerDeriv, Hyperbolic2.exists_conjugating, h'.fderiv_eq]

theorem continuous_sum_norm_sq3 {n : ℕ} : Continuous (fun v : ComplexVec n => normSq2 v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem sum_norm_sq_nonneg15 {n : ℕ} (v : ComplexVec n) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem sum_norm_sq_zero {n : ℕ} : normSq2 (0 : ComplexVec n) = 0 := by
  simp [Hyperbolic2.normSq2]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : MeasuredChart Y n)
  {W : Set (ComplexVec n)}

theorem isLocalSection_of_restrict (hW : W ⊆ C.base) {O : Set (ComplexVec n)} {σ : ComplexVec n → Y}
    (h : (C.restrict2 W).IsLocalSection O σ) : C.IsLocalSection O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem closed_restrict (hW : W ⊆ C.base) {v : Y → ComplexVec n} (h : C.Closed2 v) :
    (C.restrict2 W).Closed2 v :=
  fun O σ hs => h O σ (isLocalSection_of_restrict C hW hs)

theorem weakEquation_restrict (hW : W ⊆ C.base) {a : Y → ComplexVec n} {b : Y → ℂ} (h : C.HasWeakComplexDivergence a b) :
    (C.restrict2 W).HasWeakComplexDivergence a b :=
  fun O σ hs => h O σ (isLocalSection_of_restrict C hW hs)

omit [TopologicalSpace Y] in
theorem smooth_restrict (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.IsSmooth2 f) : (C.restrict2 W).IsSmooth2 f :=
  fun x hx => h x (hW hx)

end

theorem weighted_solution_estimate : DeriveWeightedDualEstimate := by
  intro boundedSlope hCut hInput hT hBControl n Y _ _ C φ F τ A v hC hB hφ hτ hA hTauMem hv hFi hH a K ha hK
  have hGerm := boundedSlope.germ n Y C hC
  have hasBoundedModel := boundedSlope.mass n Y C hC
  have homogCoeffs := boundedSlope.form n Y C hC
  have hSecond := boundedSlope.second
  obtain ⟨hKc, hPreliminary, ha0⟩ := hK
  obtain ⟨hMonomialDom, W, τ', hOrder, hOpenW, hKG, hGinW, hValid, hWeightedCoeff, hWeightAux9, hKappaAux11, hκ⟩ :=
    hCut n C.base K τ hB hKc hPreliminary hτ (fun y hy => (hTauMem y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans hWeightedCoeff
  have hC' : (C.restrict2 W).Good := hGerm.restrict W hOpenW hW
  have hMass2 := boundedSlope.mass n Y (C.restrict2 W) hC'
  have hμ' : (C.restrict2 W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.domain4 →
      ∀ q, MemLp g q (C.restrict2 W).μ :=
    fun E _ g hg => ((hasBoundedModel.cont E g hg).2.2 W hOpenW hValid hWeightedCoeff).2
  have hPhiAdm : C.IsSmooth2 φ := hφ.1
  have hφc : ContinuousOn φ C.domain4 := (hGerm.smooth ℝ φ hPhiAdm).1
  have hvs : C.IsSmooth2 v := (homogCoeffs.exact v hv).1
  have hvSmooth : C.Closed2 v := (homogCoeffs.exact v hv).2
  have hvc : ContinuousOn v C.domain4 := (hGerm.smooth (ComplexVec n) v hvs).1
  have hac : ContinuousOn a C.domain4 := (hGerm.smooth (ComplexVec n) a ha).1
  obtain ⟨hbs, hCoordSupport, hKAux⟩ := homogCoeffs.complexDivergence a ha
  have hCoordZeroOff : ∀ x ∈ C.domain4, C.p x ∉ K → C.complexDivergence a x = 0 := (hKAux K ⟨hKc, hPreliminary, ha0⟩).2.2
  have hbc : ContinuousOn (C.complexDivergence a) C.domain4 := (hGerm.smooth ℂ (C.complexDivergence a) hbs).1
  have hpc : ∀ (g : ComplexVec n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.domain4 :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have hTauCont := hpc τ hτ.continuousOn
  have hACont := hpc A hA
  set P := ‖∫ x, pair2 (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set curvatureMass := ∫ x, ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set massW := ∫ x, normSq2 (a x) * Real.exp (φ x) ∂(C.restrict2 W).μ with hMEstimate
  set V := ∫ x, normSq2 (v x) * Real.exp (-φ x) ∂(C.restrict2 W).μ with hV
  have hMNonneg : 0 ≤ M := integral_nonneg_of_ae <| hasBoundedModel.aeMemDomain.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have hMassNonneg : 0 ≤ curvatureMass := integral_nonneg_of_ae <| hasBoundedModel.aeMemDomain.mono fun x hx => by
    have := hTauMem (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have hIntegralRestrict : ∫ x, pair2 (v x) (a x) ∂C.μ = ∫ x, pair2 (v x) (a x) ∂(C.restrict2 W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [hasBoundedModel.aeMemDomain] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (hGinW (hKG hxK))
    simp [this, pair2]
  have hDIntegral2 : curvatureMass = ∫ x, ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.restrict2 W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [hasBoundedModel.aeMemDomain] with x hx hxW
    have : C.complexDivergence a x = 0 := hCoordZeroOff x hx fun hxK => hxW (hGinW (hKG hxK))
    simp [this]
  have hFBound : ∫ x, F x * Real.exp (-φ x) ∂(C.restrict2 W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (hasBoundedModel.aeMemDomain.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have hvIntegrable : Integrable (fun x => normSq2 (v x) * Real.exp (-φ x)) (C.restrict2 W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((continuous_sum_norm_sq3.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have hCurvIntegrable : Integrable (fun x => ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.restrict2 W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((hTauCont.add hACont).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have hFIntegrable : Integrable (fun x => F x * Real.exp (-φ x)) (C.restrict2 W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * curvatureMass + ε * ((t⁻¹ + 1) * massW + V) := by
    intro t ht ε hε hEps
    obtain ⟨κ, hκs, hKappaSecond, hPosBounds, hKappaBound11⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have hPsiEq : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, hPsiAdd⟩ := homogCoeffs.level2 φ κ hPhiAdm hκs
    rw [← hψ] at hψs hPsiAdd
    have hPsiCont : ContinuousOn ψ C.domain4 := (hGerm.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((hasBoundedModel.cont ℝ ψ hPsiCont).2.2 W hOpenW hValid hWeightedCoeff).1
    have hPsiMeas : AEStronglyMeasurable ψ (C.restrict2 W).μ := by
      rw [hμ']; exact (hasBoundedModel.cont ℝ ψ hPsiCont).1.restrict
    have hPsiEqOnK : ∀ x ∈ C.domain4, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [hPsiEq, hKappaSecond _ hxK, add_zero]
    obtain ⟨α, hMassFin, hAlphaEq, hDivMul, hNormPos, hAlphaP⟩ := hInput n Y (C.restrict2 W) ψ c a v (C.complexDivergence a) hC'
      (hPsiCont.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (weakEquation_restrict C hW hCoordSupport) (hL _ v hvc 2) (closed_restrict C hW hvSmooth)
    obtain ⟨hDefectInt, hDefectSpec⟩ := hT n Y (C.restrict2 W) ψ τ' α (C.complexDivergence a) hC' (smooth_restrict C hW hψs)
      hWeightAux9 hMassFin (hL _ _ hbc 2) hAlphaEq hDivMul
    have hDefectIntegrable : Integrable (fun x => twistedLeviForm τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.complexDivergence a x))
        (C.restrict2 W).μ := hDefectInt
    have hDefectNonpos : ∫ x, twistedLeviForm τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.complexDivergence a x) ∂(C.restrict2 W).μ ≤ 0 :=
      hDefectSpec
    have hAlphaIntegrable : Integrable (fun x => normSq2 (α x) * Real.exp (-ψ x)) (C.restrict2 W).μ := by
      have h1 : Integrable (fun x => normSq2 (α x)) (C.restrict2 W).μ := by
        have hAlphaMeas := hMassFin.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm hAlphaMeas).mp hMassFin).const_mul n)
          (continuous_sum_norm_sq3.comp_aestronglyMeasurable hAlphaMeas) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sum_norm_sq_nonneg15 _)]
        exact (boundedSlope.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable hPsiMeas.neg) ?_
      filter_upwards [hMass2.aeMemDomain] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have hAlphaIntegralNonneg : 0 ≤ ∫ x, normSq2 (α x) * Real.exp (-ψ x) ∂(C.restrict2 W).μ :=
      integral_nonneg fun x => mul_nonneg (sum_norm_sq_nonneg15 _) (Real.exp_pos _).le
    have hMassPsi : ∫ x, normSq2 (a x) * Real.exp (ψ x) ∂(C.restrict2 W).μ = massW := by
      rw [hMEstimate]
      refine integral_congr_ae ?_
      filter_upwards [hMass2.aeMemDomain] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [hPsiEqOnK x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, sum_norm_sq_zero]
    have hPairBound : ∀ x ∈ (C.restrict2 W).domain4, 2 * ‖pair2 (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (twistedLeviForm τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.complexDivergence a x) +
          ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (normSq2 (α x) * Real.exp (-ψ x)) + ε * (normSq2 (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.domain4 := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, hGerm.secAtPoint x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have hTauNonneg : 0 ≤ τ' (C.p x) := hWeightAux9.2.2.2 _
      have hPsiAddAt : C.level2 ψ x (α x) = C.level2 φ x (α x) + leviForm2 κ (C.p x) (α x) := hPsiAdd x hx (α x)
      obtain ⟨hKappaFst, hKappaSnd⟩ := hPosBounds (C.p x) hx
      have hScaledNonneg : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (normSq2 (α x) * Real.exp (-ψ x)) := by
        have := sum_norm_sq_nonneg15 (α x); positivity
      have hEpsTermNonneg : 0 ≤ ε * (normSq2 (v x) * Real.exp (-φ x)) := by
        have := sum_norm_sq_nonneg15 (v x); positivity
      have hTFNonneg : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases hxNotMem7 : C.p x ∈ hMonomialDom
      · have hTauEventually : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (hOrder.mem_nhds hxNotMem7) hKappaAux11
        have hTauEq : τ' (C.p x) = τ (C.p x) := hKappaAux11 hxNotMem7
        have hlv : leviForm2 τ' (C.p x) (α x) = leviForm2 τ (C.p x) (α x) :=
          (hSecond.secondDerivAdd n τ' τ (C.p x) (α x)).2 hTauEventually
        have hrd : realWirtingerDeriv τ' (C.p x) (α x) = realWirtingerDeriv τ (C.p x) (α x) := realDel_congr_of_eventuallyEq hTauEventually _
        have h1 := (hBControl n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.complexDivergence a x) (F x) (A (C.p x))
          (C.level2 φ x (α x)) (φ x) t ε ht hε hF0 hTauNonneg
          (show C.level2 φ x (α x) ≤ C.level2 ψ x (α x) by rw [hPsiAddAt]; linarith [hKappaSnd (α x)])
          (by rw [hy, hPsiEq]; linarith)).1 (hTauMem _ hx).2
          (by rw [hTauEq, hlv, hrd]; exact (hQ (α x)).1) (by rw [hTauEq, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, hTauEq] at h1
        have hbe : ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [hPsiEqOnK x hx hxK]
          · simp [hCoordZeroOff x hx hxK]
        rw [hbe] at h1
        linarith
      · have hxDiff2 : C.p x ∈ W \ hMonomialDom := ⟨hxW, hxNotMem7⟩
        have hbx : C.complexDivergence a x = 0 := hCoordZeroOff x hx fun hxK => hxNotMem7 (hKG hxK)
        obtain ⟨hBoundFst, hBoundSnd⟩ := hKappaBound11 _ hxDiff2
        have h2 := (hBControl n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.complexDivergence a x) (F x) (A (C.p x))
          (leviForm2 κ (C.p x) (α x)) (φ x) t ε ht hε hF0 hTauNonneg
          (show leviForm2 κ (C.p x) (α x) ≤ C.level2 ψ x (α x) by
            rw [hPsiAddAt]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, hPsiEq]; linarith)).2 (hBoundSnd (α x)) (by
            rw [hy, hPsiEq, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left hBoundFst (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (twistedLeviForm τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.complexDivergence a x) +
          ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (normSq2 (α x) * Real.exp (-ψ x)) + ε * (normSq2 (v x) * Real.exp (-φ x)))
        (C.restrict2 W).μ :=
      (((hFIntegrable.const_mul t).add ((hDefectIntegrable.add hCurvIntegrable).const_mul t⁻¹)).add (hAlphaIntegrable.const_mul _)).add
        (hvIntegrable.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (twistedLeviForm τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.complexDivergence a x) +
          ‖C.complexDivergence a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (normSq2 (α x) * Real.exp (-ψ x)) + ε * (normSq2 (v x) * Real.exp (-φ x)))
        ∂(C.restrict2 W).μ := by
      rw [hP, hIntegralRestrict, hAlphaP]
      calc 2 * ‖∫ x, pair2 (v x) (Real.exp (-ψ x) • α x) ∂(C.restrict2 W).μ‖
          ≤ 2 * ∫ x, ‖pair2 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.restrict2 W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖pair2 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.restrict2 W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (hMass2.aeMemDomain.mono hPairBound)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add hDefectIntegrable hCurvIntegrable, ← hDIntegral2] at hmono
    any_goals first
      | exact ((hFIntegrable.const_mul t).add ((hDefectIntegrable.add hCurvIntegrable).const_mul t⁻¹)).add (hAlphaIntegrable.const_mul _)
      | exact hvIntegrable.const_mul ε
      | exact (hFIntegrable.const_mul t).add ((hDefectIntegrable.add hCurvIntegrable).const_mul t⁻¹)
      | exact hAlphaIntegrable.const_mul _
      | exact hFIntegrable.const_mul t
      | exact (hDefectIntegrable.add hCurvIntegrable).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left hFBound ht.le
    have s2 := mul_le_mul_of_nonneg_left hDefectNonpos (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have hMulLe := mul_le_mul hk (hNormPos.trans hMassPsi.le) hAlphaIntegralNonneg (by positivity)
    nlinarith
  have hAMGM : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * curvatureMass := fun t ht =>
    le_of_forall_small_eps_add (key t ht)
  exact sq_le_mul_of_forall_weighted_bound (norm_nonneg _) hMNonneg hMassNonneg hAMGM

end restricted_l2_estimate_assembly

theorem restricted_l2_estimate_assembly : DeriveWeightedDualEstimate := by
  exact restricted_l2_estimate_assembly.weighted_solution_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
