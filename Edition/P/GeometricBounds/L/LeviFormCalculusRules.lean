/- Reading edition
Collects calculus rules for the Levi form and Wirtinger derivatives, including product
formulas, commutation, defect additivity and integration by parts against compactly
supported test functions.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace second_order_calculus_facts

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn)

variable {n : ℕ}

theorem eventually_diff_and_diff_fderiv_of_cont_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ComplexVec n → F} {y : ComplexVec n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem levi_form_congr_of_eventually_eq {f g : ComplexVec n → ℝ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    leviForm2 f y v = leviForm2 g y v := by
  unfold Hyperbolic2.leviForm2
  rw [h.fderiv.fderiv_eq]

theorem levi_form_add {f g : ComplexVec n → ℝ} {y : ComplexVec n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : ComplexVec n) :
    leviForm2 (fun z => f z + g z) y v = leviForm2 f y v + leviForm2 g y v := by
  obtain ⟨hf1, hf2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hf
  obtain ⟨hg1, hg2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold Hyperbolic2.leviForm2
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem levi_form_sub {f g : ComplexVec n → ℝ} {y : ComplexVec n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : ComplexVec n) :
    leviForm2 (fun z => f z - g z) y v = leviForm2 f y v - leviForm2 g y v := by
  obtain ⟨hf1, hf2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hf
  obtain ⟨hg1, hg2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold Hyperbolic2.leviForm2
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem levi_form_const_mul6 {f : ComplexVec n → ℝ} {y : ComplexVec n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : ComplexVec n) : leviForm2 (fun z => c * f z) y v = c * leviForm2 f y v := by
  obtain ⟨hf1, hf2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold Hyperbolic2.leviForm2
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem levi_const (c : ℝ) (y v : ComplexVec n) : leviForm2 (fun _ => c) y v = 0 := by
  unfold Hyperbolic2.leviForm2
  simp

theorem levi_mul {f g : ComplexVec n → ℝ} {y : ComplexVec n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : ComplexVec n) :
    leviForm2 (fun z => f z * g z) y v = f y * leviForm2 g y v + leviForm2 f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hf
  obtain ⟨hg1, hg2⟩ := eventually_diff_and_diff_fderiv_of_cont_diff hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold Hyperbolic2.leviForm2
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem realDel_eq_fderiv_combo (f : ComplexVec n → ℝ) (y v : ComplexVec n) :
    realWirtingerDeriv f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [realWirtingerDeriv, Hyperbolic2.exists_conjugating, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem two_re_realDel_mul_conj (f g : ComplexVec n → ℝ) (y v : ComplexVec n) :
    2 * (realWirtingerDeriv f y v * conj (realWirtingerDeriv g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [realDel_eq_fderiv_combo, realDel_eq_fderiv_combo]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem abs_levi_le (f : ComplexVec n → ℝ) (y v : ComplexVec n) :
    |leviForm2 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold Hyperbolic2.leviForm2
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : ComplexVec n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem fderiv_dbar_apply {g : ComplexVec n → ℂ} {y : ComplexVec n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : ComplexVec n) : fderiv ℝ (fun z => wirtingerDbar g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => wirtingerDbar g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [Hyperbolic2.wirtingerDbar]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem dbar_dbar_comm {g : ComplexVec n → ℂ} {y : ComplexVec n} (hg : ContDiffAt ℝ 2 g y) (u v : ComplexVec n) :
    wirtingerDbar (fun z => wirtingerDbar g z u) y v = wirtingerDbar (fun z => wirtingerDbar g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (eventually_diff_and_diff_fderiv_of_cont_diff hg).2
  show (fderiv ℝ (fun z => wirtingerDbar g z u) y v + I * fderiv ℝ (fun z => wirtingerDbar g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => wirtingerDbar g z v) y u + I * fderiv ℝ (fun z => wirtingerDbar g z v) y (I • u)) / 2
  rw [fderiv_dbar_apply hd, fderiv_dbar_apply hd, fderiv_dbar_apply hd, fderiv_dbar_apply hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem realDel_add {f g : ComplexVec n → ℝ} {y : ComplexVec n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : ComplexVec n) :
    realWirtingerDeriv (fun z => f z + g z) y v = realWirtingerDeriv f y v + realWirtingerDeriv g y v := by
  rw [realDel_eq_fderiv_combo, realDel_eq_fderiv_combo, realDel_eq_fderiv_combo, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem complex_deriv_congr_of_eventually_eq {f g : ComplexVec n → ℝ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    realWirtingerDeriv f y v = realWirtingerDeriv g y v := by
  rw [realDel_eq_fderiv_combo, realDel_eq_fderiv_combo, h.fderiv_eq]

theorem twisted_levi_form_add_left {τ₁ τ₂ : ComplexVec n → ℝ} {y : ComplexVec n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : ComplexVec n → ℝ) (a : ComplexVec n) (b : ℂ) :
    twistedLeviForm (τ₁ + τ₂) φ y a b = twistedLeviForm τ₁ φ y a b + twistedLeviForm τ₂ φ y a b := by
  have hl := levi_form_add h1 h2 a
  have hr := realDel_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [twistedLeviForm, Pi.add_apply]
  rw [show (τ₁ + τ₂ : ComplexVec n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem twisted_levi_form_zero_left (φ : ComplexVec n → ℝ) (y a : ComplexVec n) (b : ℂ) : twistedLeviForm 0 φ y a b = 0 := by
  have hl : leviForm2 (0 : ComplexVec n → ℝ) y a = 0 := levi_const 0 y a
  simp [twistedLeviForm, hl, realDel_eq_fderiv_combo]

theorem defect_finset_sum (k : ℕ) (t : Fin k → ComplexVec n → ℝ) (φ : ComplexVec n → ℝ) (y a : ComplexVec n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    twistedLeviForm (∑ i, t i) φ y a b = ∑ i, twistedLeviForm (t i) φ y a b := by
  induction k with
  | zero => simp [twisted_levi_form_zero_left]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, twisted_levi_form_add_left (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem defect_congr_of_eventuallyEq {τ τ' φ φ' : ComplexVec n → ℝ} {y : ComplexVec n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : ComplexVec n) (b : ℂ) : twistedLeviForm τ φ y a b = twistedLeviForm τ' φ' y a b := by
  simp only [twistedLeviForm]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, levi_form_congr_of_eventually_eq hτ, levi_form_congr_of_eventually_eq hφ, complex_deriv_congr_of_eventually_eq hτ]

theorem fderiv_eq_zero_of_eventually_zero {f : ComplexVec n → ℂ} {z : ComplexVec n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem continuous_of_zero_off_closed {F : ComplexVec n → ℂ} {K O : Set (ComplexVec n)} (hK : IsClosed K) (hKSub : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have hzNotK : z ∉ K := fun h => hz (hKSub h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds hzNotK] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem isTest_directional_combo {O : Set (ComplexVec n)} {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn O θ) (c : ℂ) (v : ComplexVec n) :
    isTestFunctionOn O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem integrable_fderiv_of_compactSupport {h : ComplexVec n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : ComplexVec n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem integral_fderiv_eq_zero {h : ComplexVec n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : ComplexVec n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrable_fderiv_of_compactSupport hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem integral_wirtinger_combo_eq_zero {h : ComplexVec n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : ComplexVec n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrable_fderiv_of_compactSupport hc hs v) ((integrable_fderiv_of_compactSupport hc hs _).const_mul c),
    integral_const_mul, integral_fderiv_eq_zero hc hs, integral_fderiv_eq_zero hc hs]
  simp

theorem integral_by_parts_on_open {O : Set (ComplexVec n)} {g θ : ComplexVec n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : isTestFunctionOn O θ) (D : (ComplexVec n → ℂ) → ComplexVec n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (hLeibniz6 : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (hDThetaCont : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (fderiv_eq_zero_of_eventually_zero (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (fderiv_eq_zero_of_eventually_zero ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (continuous_of_zero_off_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul hDThetaCont.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have hInt : Integrable (fun z => D g z * θ z) :=
    (continuous_of_zero_off_closed (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA hInt, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [hLeibniz6 z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem rounding_balance_identity (hCalc2 : FirstOrderComplexCalculus) {O : Set (ComplexVec n)} {g θ : ComplexVec n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : isTestFunctionOn O θ) (v : ComplexVec n) :
    isTestFunctionOn O (fun z => g z * θ z) ∧ isTestFunctionOn O (fun z => conj (θ z)) ∧
    isTestFunctionOn O (fun z => exists_conjugating θ z v) ∧ isTestFunctionOn O (fun z => wirtingerDbar θ z v) ∧
    ∫ y in O, g y * exists_conjugating θ y v = -∫ y in O, exists_conjugating g y v * θ y ∧
    ∫ y in O, g y * wirtingerDbar θ y v = -∫ y in O, wirtingerDbar g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hDirDeriv : ∀ f : ComplexVec n → ℂ, (fun z => exists_conjugating f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [Hyperbolic2.exists_conjugating]
    ring
  have eB : ∀ f : ComplexVec n → ℂ, (fun z => wirtingerDbar f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have hTestDir : isTestFunctionOn O (fun z => exists_conjugating θ z v) := by
    rw [hDirDeriv]
    exact isTest_directional_combo ⟨h1, h2, h3⟩ (-I) v
  have hTestB : isTestFunctionOn O (fun z => wirtingerDbar θ z v) := by
    rw [eB]
    exact isTest_directional_combo ⟨h1, h2, h3⟩ I v
  have hTestMul : isTestFunctionOn O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have hTestConj : isTestFunctionOn O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := hTestMul.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have hDiff : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨hTestMul, hTestConj, hTestDir, hTestB, ?_, ?_⟩
  · refine integral_by_parts_on_open hO hg ⟨h1, h2, h3⟩ (fun f z => exists_conjugating f z v)
      (fun f z h => by simp [Hyperbolic2.exists_conjugating, h]) ?_
      (fun z hz => (hCalc2.ring n g θ z v (dg z hz) (hDiff z)).2.2.2.2.1)
      (fun z hz => (hCalc2.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      hTestDir.1.continuous
    have := integral_wirtinger_combo_eq_zero hP1 hTestMul.2.1 (-I) v
    rw [← this, ← hDirDeriv]
  · refine integral_by_parts_on_open hO hg ⟨h1, h2, h3⟩ (fun f z => wirtingerDbar f z v)
      (fun f z h => by simp [Hyperbolic2.wirtingerDbar, h]) ?_
      (fun z hz => (hCalc2.ring n g θ z v (dg z hz) (hDiff z)).2.2.2.2.2)
      (fun z hz => (hCalc2.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      hTestB.1.continuous
    exact integral_wirtinger_combo_eq_zero hP1 hTestMul.2.1 I v

end second_order_calculus_facts

theorem second_order_calculus_facts : DeriveSecondOrderCalculus := by
  intro hCalc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨second_order_calculus_facts.levi_form_add hf hg v, second_order_calculus_facts.levi_form_sub hf hg v,
      second_order_calculus_facts.levi_form_const_mul6 hf c v, second_order_calculus_facts.levi_const c y v, ?_⟩
    rw [second_order_calculus_facts.levi_mul hf hg v, second_order_calculus_facts.two_re_realDel_mul_conj]
  · intro n f g y v
    exact ⟨second_order_calculus_facts.abs_levi_le f y v, fun h => second_order_calculus_facts.levi_form_congr_of_eventually_eq h v⟩
  · intro n g y u v hg
    exact second_order_calculus_facts.dbar_dbar_comm hg u v
  · intro n O g θ v hO hg hθ
    exact second_order_calculus_facts.rounding_balance_identity hCalc2 hO hg hθ v
  · intro n k t φ y a b h
    exact second_order_calculus_facts.defect_finset_sum k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => second_order_calculus_facts.defect_congr_of_eventuallyEq h1 h2 a b, fun hy => ?_⟩
    rw [second_order_calculus_facts.defect_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, second_order_calculus_facts.twisted_levi_form_zero_left]

end ArithmeticCore.MilnorWood2.TensorValuationExtension
