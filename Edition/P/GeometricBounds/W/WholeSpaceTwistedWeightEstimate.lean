/- Reading edition
Applies the assumed whole space estimate with the modified weight φ − log(τ + ε) and
controls the error terms to obtain the twisted integral inequality.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace whole_space_twisted_estimate

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn)

variable {n : ℕ}

lemma continuous_wirtinger_deriv_uncurry (g : ComplexVec n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : ComplexVec n × ComplexVec n => exists_conjugating g p.1 p.2) := by
  unfold exists_conjugating; fun_prop

lemma continuous_levi_form_uncurry (f : ComplexVec n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : ComplexVec n × ComplexVec n => leviForm2 f p.1 p.2) := by
  unfold leviForm2; fun_prop

lemma aestronglyMeasurable_apply_field {E : Type} [TopologicalSpace E] (F : ComplexVec n → ComplexVec n → E)
    (hF : Continuous (fun p : ComplexVec n × ComplexVec n => F p.1 p.2)) {a : ComplexVec n → ComplexVec n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma contDiff_ofReal_comp (f : ComplexVec n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma continuous_second_fderiv (f : ComplexVec n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma norm_wirtinger_deriv_le (g : ComplexVec n → ℂ) (y v : ComplexVec n) : ‖exists_conjugating g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold exists_conjugating
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : ComplexVec n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrable_of_ball_bound {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : ComplexVec n → ℝ)
    (hQ : Integrable Q) (g : ComplexVec n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (hInside2 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : ComplexVec n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact hInside2 y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma memLp_two_of_ball_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : ComplexVec n → F) (hh : MemLp h 2) (g : ComplexVec n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (hInside2 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (hInside2 y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma exists_norm_bound_on_closed_ball {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : ComplexVec n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : ComplexVec n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma twisted_norm_sq_expansion (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with hsDef
  set u := s⁻¹ with huDef5
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [huDef5, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end whole_space_twisted_estimate

namespace whole_space_twisted_estimate

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn)

variable {n : ℕ}

lemma wirtinger_deriv_zero_direction (g : ComplexVec n → ℂ) (y : ComplexVec n) : exists_conjugating g y 0 = 0 := by simp [exists_conjugating]

lemma levi_form_zero_direction (f : ComplexVec n → ℝ) (y : ComplexVec n) : leviForm2 f y 0 = 0 := by simp [leviForm2]

lemma le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma deriv_log_add_const (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma deriv_inv_add_const (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma levi_sub_log_shift (point_bound_inputs : GaloisBasis) (φ τ : ComplexVec n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : ComplexVec n) :
    leviForm2 (fun z => φ z - Real.log (τ z + ε)) y v =
      leviForm2 φ y v - ((τ y + ε)⁻¹ * leviForm2 τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖realWirtingerDeriv τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (point_bound_inputs.second.secondDerivRules n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := point_bound_inputs.leviForm2.2.2.1 (ComplexVec n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [deriv_log_add_const, deriv_inv_add_const] at h2
  exact h2

lemma wirtinger_deriv_sub_log_shift (point_bound_inputs : GaloisBasis) (φ τ : ComplexVec n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : ComplexVec n) :
    exists_conjugating (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      realWirtingerDeriv φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * realWirtingerDeriv τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (point_bound_inputs.first.ring n _ _ y v ((contDiff_ofReal_comp φ hφ).differentiable (by simp) y)
    ((contDiff_ofReal_comp _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := point_bound_inputs.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [deriv_log_add_const] at h3
  have hDzLogEq : exists_conjugating (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * realWirtingerDeriv τ y v := h3
  rw [hDzLogEq]
  rfl

lemma weak_divergence_remove_weight (point_bound_inputs : GaloisBasis) (φ : ComplexVec n → ℝ) (α : ComplexVec n → ComplexVec n) (b θ : ComplexVec n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (hSolution3 : HasWeakComplexDivergence2 univ (fun y => Real.exp (-φ y) • α y) b) (hθ : isTestFunctionOn univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + realWirtingerDeriv φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * exists_conjugating θ y (restrictToVar j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    contDiff_ofReal_comp _ (Real.contDiff_exp.comp hφ)
  have hIntByParts := point_bound_inputs.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have hContDiffTheta : ContDiff ℝ ∞ θ := hθ.1
  have h1 := hSolution3 _ hIntByParts.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have hDzExpand : ∀ y v, exists_conjugating θ y v = ∑ j, v j * exists_conjugating θ y (restrictToVar j) :=
    fun y v => (point_bound_inputs.first.coords n θ y v).1
  have hDiff28 : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      exists_conjugating (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (restrictToVar j) =
      ∑ j, α y j * exists_conjugating θ y (restrictToVar j) + θ y * realWirtingerDeriv φ y (α y) := by
    intro y
    have hm : ∀ v, exists_conjugating (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * exists_conjugating θ y v + exists_conjugating (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (point_bound_inputs.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (hContDiffTheta.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, exists_conjugating (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * realWirtingerDeriv φ y v := fun v => by
      have := point_bound_inputs.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : realWirtingerDeriv φ y (α y) = ∑ j, α y j * realWirtingerDeriv φ y (restrictToVar j) :=
      (point_bound_inputs.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have hExpMul2 : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * exists_conjugating θ y (restrictToVar j) +
      α y j * realWirtingerDeriv φ y (restrictToVar j) * θ y) * hExpMul2
  have hS : ∀ y, ∑ j, α y j * exists_conjugating θ y (restrictToVar j) = exists_conjugating θ y (α y) := fun y => (hDzExpand y _).symm
  set Q : ComplexVec n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with hNormDef2
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have hNormAlphaLe : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := le_one_add_sq ‖α y‖; have := sq_nonneg ‖b y‖; simp only [hNormDef2]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := le_one_add_sq ‖b y‖; have := sq_nonneg ‖α y‖; simp only [hNormDef2]; linarith
  have hContExp : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := hIntByParts.1.1.continuous
  obtain ⟨boundExp, hBoundExpProp, hBoundExp⟩ := exists_norm_bound_on_closed_ball R _ hContExp
  obtain ⟨boundTheta, hBoundThetaProp, hBoundTheta⟩ := exists_norm_bound_on_closed_ball R _ hContDiffTheta.continuous
  obtain ⟨boundDPhi, hBoundDPhiProp, hBoundDPhi⟩ := exists_norm_bound_on_closed_ball R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨boundDTheta, hBoundDThetaProp, hTaylorRem⟩ := exists_norm_bound_on_closed_ball R _ (hContDiffTheta.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrable_of_ball_bound (R := R) (C := boundExp) Q hQ _
      (hb.aestronglyMeasurable.mul hContExp.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hBoundExp y hy) (hb1 y) (norm_nonneg _) hBoundExpProp
  have hContPhiMap : Continuous (fun p : ComplexVec n × ComplexVec n => realWirtingerDeriv φ p.1 p.2) :=
    continuous_wirtinger_deriv_uncurry _ ((contDiff_ofReal_comp φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * realWirtingerDeriv φ y (α y)) := by
    refine integrable_of_ball_bound (R := R) (C := boundTheta * boundDPhi) Q hQ _ (by
        have h1 := aestronglyMeasurable_apply_field (realWirtingerDeriv φ) hContPhiMap hα.aestronglyMeasurable
        exact hContDiffTheta.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, realWirtingerDeriv, wirtinger_deriv_zero_direction]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hBoundTheta y hy) ?_ (norm_nonneg _) hBoundThetaProp
    calc ‖realWirtingerDeriv φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (point_bound_inputs.first.bound n φ y (α y) 0).1
      _ ≤ boundDPhi * (1 + Q y) := mul_le_mul (hBoundDPhi y hy) (hNormAlphaLe y) (norm_nonneg _) hBoundDPhiProp
  have hIntAlphaDz : Integrable (fun y => ∑ j, α y j * exists_conjugating θ y (restrictToVar j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrable_of_ball_bound (R := R) (C := boundDTheta) Q hQ _
      (aestronglyMeasurable_apply_field (exists_conjugating θ) (continuous_wirtinger_deriv_uncurry θ (hContDiffTheta.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, wirtinger_deriv_zero_direction]) (fun y hy => ?_)
    exact (norm_wirtinger_deriv_le θ y (α y)).trans (mul_le_mul (hTaylorRem y hy) (hNormAlphaLe y) (norm_nonneg _) hBoundDThetaProp)
  have hPointwiseEq : ∀ y, ((Real.exp (φ y) : ℂ) * b y + realWirtingerDeriv φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * realWirtingerDeriv φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall hPointwiseEq), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall hDiff28)]
  rw [integral_add hIntAlphaDz hI2]
  ring

end whole_space_twisted_estimate

namespace whole_space_twisted_estimate

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn)

theorem twisted_integral_estimate : DeriveWholeSpaceTwistedEstimate := by
  intro point_bound_inputs hW n φ τ α b γ R hφ hτ hTauSpec hα hb hγ hR hSetupProp hCond hSolution3
  have hAlphaMeas := hα.aestronglyMeasurable
  have hbMeas := hb.aestronglyMeasurable
  have hIntAlphaSq : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hAlphaMeas).1 hα
  have hIntBSq : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hbMeas).1 hb
  have hIntegrableSum2 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : ComplexVec n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with hNormDef2
  have hQ : Integrable Q := (hIntAlphaSq.add hIntBSq).add hIntegrableSum2
  have hGammaSqNonneg : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := hGammaSqNonneg y; simp only [hNormDef2]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := hGammaSqNonneg y; simp only [hNormDef2]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [hNormDef2]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := hGammaSqNonneg y; simp only [hNormDef2]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := continuous_second_fderiv φ hφ
  have hτ2 := continuous_second_fderiv τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have hExpPhiCont : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, hPhiTwoBound⟩ := exists_norm_bound_on_closed_ball R _ hφ2
  obtain ⟨c2, hTauTwoConstNonneg, hTauTwoBound⟩ := exists_norm_bound_on_closed_ball R _ hτ2
  obtain ⟨tauDerivBound, hc3, hTauDerivBound⟩ := exists_norm_bound_on_closed_ball R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨tauBound, hTauBoundNonneg, hTauBound⟩ := exists_norm_bound_on_closed_ball R _ hτ.continuous
  obtain ⟨expPhiBound, hExpPhiBoundNonneg, hExpPhiBound⟩ := exists_norm_bound_on_closed_ball R _ hExpPhiCont
  obtain ⟨pcBound, hPcBoundNonneg, hPcBound⟩ := exists_norm_bound_on_closed_ball R _ hPc
  have hAbsTauLe : ∀ y, ‖y‖ ≤ R → |τ y| ≤ tauBound := fun y hy => by
    have := hTauBound y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ pcBound := fun y hy => by
    have := hPcBound y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hExpPhiLe : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ expPhiBound := fun y hy => by
    have := hExpPhiBound y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have hLeviPhiBound : ∀ y, ‖y‖ ≤ R → |leviForm2 φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (point_bound_inputs.second.secondDerivAdd n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (hPhiTwoBound y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |leviForm2 τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (point_bound_inputs.second.secondDerivAdd n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (hTauTwoBound y hy) (sq_nonneg _))
  have hWirtingerTauBound : ∀ y, ‖y‖ ≤ R → ‖realWirtingerDeriv τ y (α y)‖ ≤ tauDerivBound * ‖α y‖ := fun y hy =>
    (point_bound_inputs.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (hTauDerivBound y hy) (norm_nonneg _))
  have hLeviPhiMeas := aestronglyMeasurable_apply_field (leviForm2 φ) (continuous_levi_form_uncurry φ hφ2) hAlphaMeas
  have hLeviTauMeas := aestronglyMeasurable_apply_field (leviForm2 τ) (continuous_levi_form_uncurry τ hτ2) hAlphaMeas
  have hrm := aestronglyMeasurable_apply_field (realWirtingerDeriv τ)
    (continuous_wirtinger_deriv_uncurry _ ((contDiff_ofReal_comp τ hτ).continuous_fderiv (by simp))) hAlphaMeas
  have hIntTauLeviPhi : Integrable (fun y => τ y * leviForm2 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := tauBound * c1 * pcBound) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul hLeviPhiMeas).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, levi_form_zero_direction]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |leviForm2 φ y (α y)| * Real.exp (-φ y) ≤ tauBound * (c1 * ‖α y‖ ^ 2) * pcBound :=
          mul_le_mul (mul_le_mul (hAbsTauLe y hy) (hLeviPhiBound y hy) (abs_nonneg _) hTauBoundNonneg) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg hTauBoundNonneg (mul_nonneg hc1 (sq_nonneg _)))
      _ = tauBound * c1 * pcBound * ‖α y‖ ^ 2 := by ring
      _ ≤ tauBound * c1 * pcBound * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg hTauBoundNonneg hc1) hPcBoundNonneg)
  have hIntLeviTau : Integrable (fun y => leviForm2 τ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := c2 * pcBound) Q hQ _ (hLeviTauMeas.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, levi_form_zero_direction]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |leviForm2 τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * pcBound :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hTauTwoConstNonneg (sq_nonneg _))
      _ = c2 * pcBound * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * pcBound * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hTauTwoConstNonneg hPcBoundNonneg)
  have hIntTauBSqExp : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := tauBound * expPhiBound) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (hbMeas.norm.pow 2)).mul hExpPhiCont.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ tauBound * ‖b y‖ ^ 2 * expPhiBound :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hAbsTauLe y hy) (sq_nonneg _)) (hExpPhiLe y hy)
            (Real.exp_pos _).le (mul_nonneg hTauBoundNonneg (sq_nonneg _))
      _ = tauBound * expPhiBound * ‖b y‖ ^ 2 := by ring
      _ ≤ tauBound * expPhiBound * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg hTauBoundNonneg hExpPhiBoundNonneg)
  have hIntCrossTerm : Integrable (fun y => (b y * conj (realWirtingerDeriv τ y (α y))).re) := by
    refine integrable_of_ball_bound (R := R) (C := tauDerivBound) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (hbMeas.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (realWirtingerDeriv τ y (α y))).re| ≤ ‖b y * conj (realWirtingerDeriv τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖realWirtingerDeriv τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (tauDerivBound * ‖α y‖) := mul_le_mul_of_nonneg_left (hWirtingerTauBound y hy) (norm_nonneg _)
      _ = tauDerivBound * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ tauDerivBound * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have hIntLeviPhiExp : Integrable (fun y => leviForm2 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := c1 * pcBound) Q hQ _ (hLeviPhiMeas.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, levi_form_zero_direction]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |leviForm2 φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * pcBound :=
          mul_le_mul (hLeviPhiBound y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * pcBound * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * pcBound * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 hPcBoundNonneg)
  have hIntBSqExp : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := expPhiBound) Q hQ _
      ((hbMeas.norm.pow 2).mul hExpPhiCont.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * expPhiBound :=
          mul_le_mul (hB y) (hExpPhiLe y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = expPhiBound * (1 + Q y) := by ring
  have hIntGammaSqExp : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrable_of_ball_bound (R := R) (C := pcBound) Q hQ _
      ((hIntegrableSum2.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (hGammaSqNonneg y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (hGammaSqNonneg y),
      mul_le_mul_of_nonneg_right (hG y) hPcBoundNonneg, Real.exp_pos (-φ y), hGammaSqNonneg y]
  set D : ComplexVec n → ℝ := fun y => twistedLeviForm τ φ y (α y) (b y) with hDDef
  set Y : ComplexVec n → ℝ := fun y => leviForm2 φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with hYDef
  have hIntD : Integrable D := by
    refine (((hIntTauLeviPhi.sub hIntLeviTau).sub hIntTauBSqExp).sub (hIntCrossTerm.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, hDDef, twistedLeviForm]
    ring
  have hIntY : Integrable Y := ((hIntLeviPhiExp.sub hIntBSqExp).sub hIntGammaSqExp).congr (Eventually.of_forall fun y => rfl)
  have hContPhiMap2 : Continuous (fun p : ComplexVec n × ComplexVec n => realWirtingerDeriv φ p.1 p.2) :=
    continuous_wirtinger_deriv_uncurry _ ((contDiff_ofReal_comp φ hφ).continuous_fderiv (by simp))
  obtain ⟨phiDerivBound, hPhiDerivBoundNonneg, hTaylorBound⟩ := exists_norm_bound_on_closed_ball R _ (hφ.continuous_fderiv (by simp))
  set β : ComplexVec n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + realWirtingerDeriv φ y (α y) with hBetaDef
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      memLp_two_of_ball_bound (R := R) (C := expPhiBound) b hb _
        ((Complex.continuous_ofReal.comp hExpPhiCont).aestronglyMeasurable.mul hbMeas)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hExpPhiLe y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => realWirtingerDeriv φ y (α y)) 2 :=
      memLp_two_of_ball_bound (R := R) (C := phiDerivBound) α hα _ (aestronglyMeasurable_apply_field (realWirtingerDeriv φ) hContPhiMap2 hAlphaMeas)
        (fun y hy => by simp [(hR y hy).1, realWirtingerDeriv, wirtinger_deriv_zero_direction])
        (fun y hy => (point_bound_inputs.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (hTaylorBound y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [hBetaDef, h1, h2, realWirtingerDeriv, wirtinger_deriv_zero_direction], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have hWeakDeriv : ∀ θ, isTestFunctionOn univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * exists_conjugating θ y (restrictToVar j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * wirtingerDbar θ y (restrictToVar j) - α y j * wirtingerDbar θ y (restrictToVar k)) := by
    intro θ hθ
    refine ⟨weak_divergence_remove_weight point_bound_inputs φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) hSolution3 hθ,
      fun j k => ?_⟩
    have h := hCond θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [hTauSpec z]
    obtain ⟨ψ, hPsiDef⟩ : ∃ ψ : ComplexVec n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [hPsiDef]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : ComplexVec n → ℝ := fun y => leviForm2 ψ y (α y) * Real.exp (-ψ y) with hDef10
    set fR : ComplexVec n → ℝ := fun y => (‖β y - ∑ j, exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with hEvalEq29
    have hIntLe : ∫ y, fL y ≤ ∫ y, fR y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp hWeakDeriv
    have hDiff28 : ∀ y, fL y - fR y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j) * α y j =
          exists_conjugating (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(point_bound_inputs.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hExpMul2 : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [hPsiDef, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have hPsiDzEq : exists_conjugating (fun z => (ψ z : ℂ)) y (α y) =
          realWirtingerDeriv φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * realWirtingerDeriv τ y (α y) := by
        rw [hPsiDef]; exact wirtinger_deriv_sub_log_shift point_bound_inputs φ τ ε hφ hτ hpos y (α y)
      have hLeviPsiEq : leviForm2 ψ y (α y) = leviForm2 φ y (α y) - ((τ y + ε)⁻¹ * leviForm2 τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖realWirtingerDeriv τ y (α y)‖ ^ 2) := by
        rw [hPsiDef]; exact levi_sub_log_shift point_bound_inputs φ τ ε hφ hτ hpos y (α y)
      have hBetaSubEq : β y - (realWirtingerDeriv φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * realWirtingerDeriv τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * realWirtingerDeriv τ y (α y) := by
        simp only [hBetaDef]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [hSetupProp y h]
      simp only [hDef10, hEvalEq29]
      rw [hsum, hPsiDzEq, hBetaSubEq, hLeviPsiEq, hExpMul2]
      exact twisted_norm_sq_expansion (τ y) ε (leviForm2 φ y (α y)) (leviForm2 τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (realWirtingerDeriv τ y (α y)) (hpos y).ne' hPQ hΓ
    have hPsiCont := continuous_second_fderiv ψ hψ
    have hExpNegPsiCont : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, hd1Nonneg, hd1Bound⟩ := exists_norm_bound_on_closed_ball R _ hPsiCont
    obtain ⟨d2, hd2Nonneg, hd2Bound⟩ := exists_norm_bound_on_closed_ball R _ hExpNegPsiCont
    have hIntFL : Integrable fL := by
      refine integrable_of_ball_bound (R := R) (C := d1 * d2) Q hQ _
        ((aestronglyMeasurable_apply_field (leviForm2 ψ) (continuous_levi_form_uncurry ψ hPsiCont) hAlphaMeas).mul hExpNegPsiCont.aestronglyMeasurable)
        (fun y hy => by simp [hDef10, (hR y hy).1, levi_form_zero_direction]) (fun y hy => ?_)
      simp only [hDef10]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |leviForm2 ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (point_bound_inputs.second.secondDerivAdd n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (hd1Bound y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := hd2Bound y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |leviForm2 ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hd1Nonneg (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hd1Nonneg hd2Nonneg)
    have hfR : Integrable fR := by
      refine (hIntFL.sub (hIntD.add (hIntY.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [hDiff28 y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - fR y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [hDiff28 y])
    have e2 := integral_sub (hIntFL.sub hfR) (hIntY.const_mul ε)
    have hIntSub := integral_sub hIntFL hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, hIntSub, integral_const_mul]
    linarith
  refine ⟨hIntD, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end whole_space_twisted_estimate

theorem whole_space_twisted_estimate : DeriveWholeSpaceTwistedEstimate := by
  exact whole_space_twisted_estimate.twisted_integral_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
