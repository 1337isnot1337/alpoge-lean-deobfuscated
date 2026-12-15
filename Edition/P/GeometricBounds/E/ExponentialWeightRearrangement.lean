/- Reading edition
Rewrites an exponential weight times L as a scaled exponential with shifted logarithmic
exponent and assembles a weighted bound from lifting and adjoint inputs.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2)

theorem exp_weight_rearrange (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem normSq_nonneg18 {m : ℕ} (z : ComplexVec m) : 0 ≤ normSq2 z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem weighted_bound_assembly : DeriveTubeToGlobalExtension := by
  intro hSlopeInput hTowerSpan hAdjointAux offCoordinateLift_of_bounded_lifts equivariantAdjointSubring
  obtain ⟨c0, hcZero⟩ := offCoordinateLift_of_bounded_lifts
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 hMBound hg hgAux
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.ChartProperties := hSlopeInput.germ (n + 1) Y C hC
  have hM : C.CoverMeasureFacts := hSlopeInput.mass (n + 1) Y C hC
  have hF : C.Approximation3 := hSlopeInput.form (n + 1) Y C hC
  have hSpanAt := hTowerSpan n a
  have hAnalytic : ∀ z, AnalyticAt ℂ (affineGraphEquation a) z := fun z => (hSpanAt.1 z).1
  have hlc : Continuous (affineGraphEquation a) := continuous_iff_continuousAt.2 fun z => (hAnalytic z).continuousAt
  have hMaxNonneg : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have hNormNonneg : 0 ≤ normSq2 a := normSq_nonneg18 a
  set S : Set (ComplexVec (n + 1)) := C.base ∩ {z | ‖affineGraphEquation a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have hSSub : S ⊆ C.base := inter_subset_left
  have hMeasurable : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.restrict2 S).Good := hG.restrict S hSo hSSub
  have hGerm : (C.restrict2 S).ChartProperties := hSlopeInput.germ (n + 1) Y _ hCS
  have hMass2 : (C.restrict2 S).CoverMeasureFacts := hSlopeInput.mass (n + 1) Y _ hCS
  obtain ⟨G, v, hG11, hGEq, hPointwise⟩ := hcZero n Y C a g ε hC hε0 hg
  set κ : ComplexVec (n + 1) → ℝ := fun z => Real.log (1 + normSq2 z) with hκ
  set f : ComplexVec (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖affineGraphEquation a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + normSq2 a)) with hK0
  set s : ComplexVec (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have hKappa : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ leviForm2 κ z w := fun z =>
    (hAdjointAux (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, leviForm2 f z w =
        ε ^ 2 * ‖fderiv ℂ (affineGraphEquation a) z w‖ ^ 2 / (ε ^ 2 + ‖affineGraphEquation a z‖ ^ 2) ^ 2 :=
    fun z => (hAdjointAux (n + 1) z (ε ^ 2) hε2).2 (affineGraphEquation a) (hAnalytic z)
  have hfl : ∀ z w, 0 ≤ leviForm2 f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have hsSmooth : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (hKappa z).1).sub contDiffAt_const
  have hLeviSub : ∀ z w, leviForm2 s z w = leviForm2 f z w - leviForm2 κ z w := by
    intro z w
    have h2 : ∀ {q : ComplexVec (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := hSlopeInput.second.secondDerivRules (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (hKappa z).1)) contDiffAt_const
    have e2 := hSlopeInput.second.secondDerivRules (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (hKappa z).1)
    calc leviForm2 s z w = leviForm2 (fun z => f z - κ z) z w - leviForm2 (fun _ => K0) z w := e1.2.1
      _ = leviForm2 f z w - leviForm2 κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := normSq_nonneg18 z
    have hl := (hSpanAt.1 z).2.1
    have hEpsSqLeOne : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hMBound
    have key : ε ^ 2 + ‖affineGraphEquation a z‖ ^ 2 ≤ (1 + normSq2 z) * (2 * (1 + normSq2 a)) := by
      nlinarith [mul_nonneg hNormNonneg hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have hKappaSmooth2 : ContDiffOn ℝ ∞ κ C.base := fun z _ => (hKappa z).1.contDiffWithinAt
  have hFormBound := hF.level2 φ κ hφ.1 hKappaSmooth2
  have hWeight : C.IsSmoothPlurisubharmonic φ' :=
    ⟨hFormBound.1, fun x hx w => by
      rw [hFormBound.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((hKappa _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with hFDef
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have hIndicatorEq : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have hgCont : ContinuousOn g (C.p ⁻¹' S) := (hGerm.smooth ℂ g (hGerm.holomorphic_criterion g hg).1).1
  have hφc : ContinuousOn φ' C.domain4 := (hG.smooth ℝ φ' hWeight.1).1
  have hPreimageSub : C.p ⁻¹' S ⊆ C.domain4 := preimage_mono hSSub
  have hhCont : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (hgCont.norm.pow 2)).mul (hφc.mono hPreimageSub).neg.rexp
  have hhMeas : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (hMass2.cont ℝ h hhCont).1
  have hhNonneg : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg hMaxNonneg hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have hLintegralLe : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg hMaxNonneg hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hMaxNonneg hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨hhMeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hhNonneg)]
    exact lt_of_le_of_lt hLintegralLe (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [hIndicatorEq, integrable_indicator_iff hMeasurable]; exact hhi
  have hPosData : ∀ x ∈ C.domain4, 0 ≤ F x ∧ ∀ w, 0 ≤ C.level2 φ' x w + leviForm2 s (C.p x) w ∧
      ‖pair2 (v x) w‖ ^ 2 ≤ F x * (C.level2 φ' x w + leviForm2 s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.level2 φ' x w + leviForm2 s (C.p x) w = C.level2 φ x w + leviForm2 f (C.p x) w := by
      intro w; rw [hFormBound.2 x hx w, hLeviSub]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg hMaxNonneg hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.level2 φ x w + leviForm2 f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, hMem185, hb⟩ := hPointwise x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have hFx : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [hFx]
      calc ‖pair2 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * leviForm2 f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * leviForm2 f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.level2 φ x w + leviForm2 f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hMaxNonneg hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have hInnerBound : ε ≤ ‖affineGraphEquation a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : pair2 (0 : ComplexVec (n + 1)) w = 0 := by simp [pair2]
      rw [(hMem185 hInnerBound).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, hEst⟩ := equivariantAdjointSubring (n + 1) Y C φ' F s v hC hpc hWeight
    (fun z _ => (hsSmooth z).contDiffWithinAt) (fun z _ => hs0 z) hG11 hint hPosData
  have hIntLe : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), hIndicatorEq, integral_indicator hMeasurable,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall hhNonneg), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - affineGraphEquation a (C.p x) * u x, hGEq u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := hPointwise x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have hsContinuous : Continuous s := continuous_iff_continuousAt.2 fun z => (hsSmooth z).continuousAt
  have huc : ContinuousOn u C.domain4 := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with hhAux
  have hContHsq : ContinuousOn h2 C.domain4 :=
    (huc.norm.pow 2).mul (hφc.sub (hsContinuous.comp hC.cont).continuousOn).neg.rexp
  have hMeasHsq : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 hContHsq).1.aemeasurable
  have hCoefNonneg : 0 ≤ 4 * (1 + normSq2 a) := by linarith
  have hWeightLe8 : ∀ᵐ x ∂C.μ, wt (fun x => G x - affineGraphEquation a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + normSq2 a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.aeMemDomain] with x hx
    obtain ⟨hBoundX, -, hMem185, -⟩ := hPointwise x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [normSq_nonneg18 (C.p x)])
    have hWeightEq : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2 := by positivity
    have hExpEq : e * (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2) =
        2 * (1 + normSq2 a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, hWeightEq]
      exact exp_weight_rearrange _ _ _ _ hL (by linarith)
    have hr : ‖G x - affineGraphEquation a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + normSq2 a) * h2 x := by
      have e1 : ‖G x - affineGraphEquation a (C.p x) * u x‖ ≤ ‖G x‖ + ‖affineGraphEquation a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - affineGraphEquation a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖affineGraphEquation a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - affineGraphEquation a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (affineGraphEquation a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖affineGraphEquation a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - affineGraphEquation a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖affineGraphEquation a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖affineGraphEquation a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + normSq2 a) * h2 x := by rw [hExpEq, hhAux]; ring
    have hNormLe : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hBoundX 2) _ he0.le (sq_nonneg _)
        rw [he, hWeightEq, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have hInnerBound : ε ≤ ‖affineGraphEquation a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (hMem185 hInnerBound).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - affineGraphEquation a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - affineGraphEquation a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + normSq2 a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + normSq2 a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hCoefNonneg (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hCoefNonneg, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le hMBound)
  calc ∫⁻ x, wt (fun x => G x - affineGraphEquation a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + normSq2 a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae hWeightLe8
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + normSq2 a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (hMeasHsq.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hMeasurable]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + normSq2 a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact hgAux.trans (by gcongr)
        · exact hEst.trans hIntLe
    _ = ENNReal.ofReal (2 + 4 * (1 + normSq2 a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul hCoefNonneg,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg hCoefNonneg (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + normSq2 a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end ArithmeticCore.MilnorWood2.TensorValuationExtension
