/- Reading edition
Combines softplus derivative estimates, Levi form identities, and compactness on
normalized cone points to establish the admissible weight minorant condition.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

private def scaledSoftplus (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def scaledSigmoid (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma cont_diff_softplus (w : ℝ) : ContDiff ℝ ∞ (scaledSoftplus w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma has_deriv_at_exp_div_const (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma deriv_softplus_eq_sigmoid {w : ℝ} (hw : w ≠ 0) : deriv (scaledSoftplus w) = scaledSigmoid w := by
  funext s
  have h := (((has_deriv_at_exp_div_const w s).const_add 1).log (by positivity)).const_mul w
  rw [show scaledSoftplus w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, scaledSigmoid]
  field_simp

private lemma deriv_sigmoid {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (scaledSigmoid w) s = scaledSigmoid w s * (1 - scaledSigmoid w s) / w := by
  have h := (has_deriv_at_exp_div_const w s).div ((has_deriv_at_exp_div_const w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show scaledSigmoid w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma sigmoid_pos (w s : ℝ) : 0 < scaledSigmoid w s := by
  unfold scaledSigmoid; positivity

private lemma sigmoid_lt_one (w s : ℝ) : scaledSigmoid w s < 1 := by
  unfold scaledSigmoid
  rw [div_lt_one (by positivity)]
  linarith

private lemma softplus_nonneg {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ scaledSoftplus w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma sub_softplus_nonpos {w : ℝ} (hw : 0 < w) (s : ℝ) : s - scaledSoftplus w s ≤ 0 := by
  unfold scaledSoftplus
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma softplus_le_mul_log_two_of_sigmoid_le_half {w s : ℝ} (hw : 0 < w) (h : scaledSigmoid w s ≤ 1 / 2) :
    scaledSoftplus w s ≤ w * Real.log 2 := by
  unfold scaledSigmoid at h
  unfold scaledSoftplus
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma one_le_exp_div_of_half_le_sigmoid {w s : ℝ} (h : 1 / 2 ≤ scaledSigmoid w s) : 1 ≤ Real.exp (s / w) := by
  unfold scaledSigmoid at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma nonneg_of_half_le_sigmoid {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ scaledSigmoid w s) : 0 ≤ s := by
  have h1 := one_le_exp_div_of_half_le_sigmoid h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma neg_mul_log_two_le_sub_softplus {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ scaledSigmoid w s) :
    -(w * Real.log 2) ≤ s - scaledSoftplus w s := by
  have h1 := one_le_exp_div_of_half_le_sigmoid h
  unfold scaledSoftplus
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma abs_lt_mul_log_inv_of_sigmoid_bounds {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < scaledSigmoid w s)
    (h₂ : scaledSigmoid w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold scaledSigmoid at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hEpsLtHalf : ε < 1 / 2 := by nlinarith
  have hELtInv : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have hLogLt : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 hELtInv
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma fderiv_fderiv_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have hFderivEq3 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hH3
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (hH3.differentiableAt (by norm_num))
  rw [hFderivEq3.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma fderiv_fderiv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have hFderivEq3 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hH3
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hH3.differentiableAt (by norm_num))
  rw [hFderivEq3.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma levi_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    leviForm2 (f - h) y v = leviForm2 f y v - leviForm2 h y v := by
  simp only [leviForm2, fderiv_fderiv_sub hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma levi_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    leviForm2 (f + h) y v = leviForm2 f y v + leviForm2 h y v := by
  simp only [leviForm2, fderiv_fderiv_add hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma continuous_on_complex_deriv_norm_sq {N : ℕ} {t : ComplexVec N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : ComplexVec N → ComplexVec N} (hWitness : Continuous v) :
    ContinuousOn (fun y => ‖exists_conjugating (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply hWitness.continuousOn
  have h2 := hD.clm_apply (hWitness.const_smul I).continuousOn
  simp only [exists_conjugating]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma continuous_sq_norm {N : ℕ} : Continuous (normSq2 : ComplexVec N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma exists_mem_with_complex_deriv_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (hNonzero : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, exists_conjugating (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have hWirtinger : ∀ v, exists_conjugating (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [exists_conjugating, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have hSmulDecomp : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v hWitness => by
        have hIISmul : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [hSmulDecomp, map_add, map_smul D c.re v, map_smul D c.im (I • v), hWitness.1, hWitness.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, hSmulDecomp c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), hIISmul, map_neg, hWitness.1, hWitness.2]; simp }
  by_contra h
  push Not at h
  have hSSubW : s ⊆ W := fun v hWitness => by
    have h0 := h v hWitness
    rw [hWirtinger] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have hRe := congrArg Complex.re h1
    have hIm := congrArg Complex.im h1
    simp at hRe hIm
    exact ⟨hRe, hIm⟩
  exact hNonzero (Submodule.span_le.mpr hSSubW hV).1

private lemma exists_uniform_pos_lower_bound_near_zeros {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, hMinOn⟩ := hS.exists_isMinOn hNonzero (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy hNormLt9 => ?_⟩
  have := isMinOn_iff.mp hMinOn y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma exists_smul_unit_period_point {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.periodPoints2) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.periodPoints2 | normSq2 z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < normSq2 y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (normSq2 y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [normSq2, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * normSq2 y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma regular_potential_add2 {N : ℕ} {f h : ComplexVec N → ℝ} (hf : isScaleInvariantSmooth f) (hh : isScaleInvariantSmooth h) :
    isScaleInvariantSmooth (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma regular_potential_sub {N : ℕ} {f h : ComplexVec N → ℝ} (hf : isScaleInvariantSmooth f) (hh : isScaleInvariantSmooth h) :
    isScaleInvariantSmooth (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem softplus_smoothing_step : AdmissibleWeightMinorantStep := by
  intro hAnalytic hInitial hIdem hFormHeight hLocalEstimates hAddStep N n C δ φ ψ η hn hη hφ hψ hEvalNeZero
  obtain ⟨hPhiMem, hPhiPos⟩ := hφ
  have hConeData := hIdem N n C.toCone
  have hNeZero : ∀ y ∈ C.periodPoints2, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (ComplexVec N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hSmoothAt : ∀ {f : ComplexVec N → ℝ}, isScaleInvariantSmooth f → ∀ {y : ComplexVec N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (ComplexVec N) := {y ∈ C.periodPoints2 | normSq2 y = 1} with hS4
  have hCompactS : IsCompact S := hConeData.1
  have hSSubPeriod : S ⊆ C.periodPoints2 := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hNeZero y hy.1
  obtain ⟨ε₁, hε₁, hEps1Spec⟩ := (hLocalEstimates N n C δ hn).2.2.2 φ hPhiMem S hSSubPeriod hCompactS (fun y hy => hPhiPos y hy.1)
  have hNhds := hEps1Spec.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (hPhiMem.1.continuousOn.mono hS0)
  set K : Set (ComplexVec N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with hKDef
  have hCompactK : IsCompact K :=
    hCompactS.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hCompactS.isClosed isClosed_Iic) inter_subset_left
  have hKSubPeriod : K ⊆ C.periodPoints2 := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, hEps2Spec⟩ := (hLocalEstimates N n C δ hn).2.2.2 ψ hψ K hKSubPeriod hCompactK (fun y hy => hEvalNeZero y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have hEps2Self := hEps2Spec.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with hEtaOneDef
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hEta1LeEps : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have hEta1LeEta : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, hInv, hApproxOnCone, hApproxBound⟩ := hAddStep N n C.toCone (ψ - φ) (regular_potential_sub hψ hPhiMem) η₁ hη₁
  set ψ₁ := ψ + g with hPsiOneDef2
  have hPsi1Smooth : isScaleInvariantSmooth ψ₁ := regular_potential_add2 hψ hInv
  set t := φ - ψ₁ with htDef2
  have htSmooth : isScaleInvariantSmooth t := regular_potential_sub hPhiMem hPsi1Smooth
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [htDef2, hPsiOneDef2, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (hFormHeight N n C δ φ hPhiMem).2.1
  obtain ⟨b₂, hb₂⟩ := (hFormHeight N n C δ ψ₁ hPsi1Smooth).2.1
  set B := |b₁| + |b₂| with hBDef
  have hB : 0 ≤ B := by positivity
  have hFormNonneg : ∀ y ∈ C.periodPoints2, ∀ V, 0 ≤ projectiveMetricSq y V := fun y hy V => (((hInitial N 0).2 y (hNeZero y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.periodPoints2, ∀ V, |leviForm2 φ y V - leviForm2 ψ₁ y V| ≤ B * projectiveMetricSq y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := hFormNonneg y hy V
    calc |leviForm2 φ y V - leviForm2 ψ₁ y V| ≤ |leviForm2 φ y V| + |leviForm2 ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * projectiveMetricSq y V + b₂ * projectiveMetricSq y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * projectiveMetricSq y V + |b₂| * projectiveMetricSq y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * projectiveMetricSq y V := by rw [hBDef]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := hConeData.2.1
  set polyMaps : Fin R → ComplexVec N → ComplexVec N := fun i y l => MvPolynomial.eval y (σ i l) with hcAux3
  have hPolyMem : ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y (polyMaps i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hPolyCont : ∀ i, Continuous (polyMaps i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : ComplexVec N → ℝ := fun y => ∑ i, ‖exists_conjugating (fun z => (t z : ℂ)) y (polyMaps i y)‖ ^ 2 with hPEq
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => continuous_on_complex_deriv_norm_sq htSmooth.1 (hPolyCont i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hPPos : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy hNormLt9
    have hy0 := hNeZero y hy.1
    obtain ⟨V, hVSpec, hV⟩ := hApproxBound y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (hSmoothAt htSmooth hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, hWitness⟩ := exists_mem_with_complex_deriv_ne_zero hdiff ((hσ y hy.1 V).1 hVSpec) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hWitness) 2⟩
  obtain ⟨τ₀, hTau0Pos, m, hm, hTauSpec⟩ := exists_uniform_pos_lower_bound_near_zeros hCompactS (htSmooth.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) hPPos
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, projectiveMetricSq y (polyMaps i y) ≤ F := by
    obtain ⟨F, hF⟩ := hCompactS.exists_bound_of_continuousOn (f := fun y => ∑ i, normSq2 (polyMaps i y))
      (continuous_finsetSum _ fun i _ => continuous_sq_norm.comp (hPolyCont i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, projectiveMetricSq y (polyMaps i y) ≤ ∑ i, normSq2 (polyMaps i y) := Finset.sum_le_sum fun i _ => by
          have := (((hInitial N 0).2 y (hNeZero y hy.1)).2 (polyMaps i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with hEpsThreeDef
  have hEps3Pos : 0 < ε₃ := lt_min hε₁ hε₂
  have hEps3LeEps1 : ε₃ ≤ ε₁ := min_le_left _ _
  have hEps3LeEps2 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with hEpsDef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hEpsLeQuarter : ε ≤ 1 / 4 := min_le_left _ _
  have hEpsBLe : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with hLDef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with hFPrimeDef
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with hwDef
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hwLe : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hwLLt : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have hBFLt : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hwLogLe : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left hLogTwoLeOne hw.le
  have hκ : ContDiff ℝ ∞ (scaledSoftplus w) := cont_diff_softplus w
  set χ : ComplexVec N → ℝ := φ - scaledSoftplus w ∘ t with hChiDef
  have hChiEq : ∀ z, χ z = φ z - scaledSoftplus w (t z) := fun z => rfl
  have hChiSmooth : isScaleInvariantSmooth χ := ⟨hPhiMem.1.sub (hκ.comp_contDiffOn htSmooth.1), fun c y hc => by
    rw [hChiEq, hChiEq, hPhiMem.2 c y hc, htSmooth.2 c y hc]⟩
  have hLeviChi : ∀ y, y ≠ 0 → ∀ V, leviForm2 χ y V = leviForm2 φ y V - scaledSigmoid w (t y) * (leviForm2 φ y V - leviForm2 ψ₁ y V) -
      scaledSigmoid w (t y) * (1 - scaledSigmoid w (t y)) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have hKappaDiff : ContDiffAt ℝ 2 (scaledSoftplus w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : leviForm2 χ y V = leviForm2 φ y V - leviForm2 (scaledSoftplus w ∘ t) y V :=
      levi_sub (hSmoothAt hPhiMem hy) (hKappaDiff.comp y (hSmoothAt htSmooth hy)) V
    have h2' := hAnalytic.2.2.1 (ComplexVec N) (scaledSoftplus w) t y V (hSmoothAt htSmooth hy) hKappaDiff
    have h3 : leviForm2 t y V = leviForm2 φ y V - leviForm2 ψ₁ y V := levi_sub (hSmoothAt hPhiMem hy) (hSmoothAt hPsi1Smooth hy) V
    rw [deriv_softplus_eq_sigmoid hw.ne', deriv_sigmoid hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have hFormChi : ∀ y, y ≠ 0 → ∀ V, C.tripleForm δ χ y V = (1 - scaledSigmoid w (t y)) * C.tripleForm δ φ y V +
      scaledSigmoid w (t y) * C.tripleForm δ ψ₁ y V -
      scaledSigmoid w (t y) * (1 - scaledSigmoid w (t y)) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [MetricCone3.tripleForm]
    rw [hLeviChi y hy V]
    ring
  have hChiCond : ∀ y ∈ S, C.IsGoodPoint3 δ χ y := by
    intro y hy
    have hy0 := hNeZero y hy.1
    have hKappaProp1 := sigmoid_pos w (t y)
    have hKappaProp2 := sigmoid_lt_one w (t y)
    set lam := scaledSigmoid w (t y) with hLamBound
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg hKappaProp1.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine hNhds y hy hy.1 χ ?_ ?_
      · have := softplus_le_mul_log_two_of_sigmoid_le_half hw (s := t y) (by linarith)
        rw [hChiEq]
        linarith
      · intro V _
        rw [hLeviChi y hy0 V]
        have hf := hFormNonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * projectiveMetricSq y V) ≤ ε₁ * projectiveMetricSq y V := by
          calc lam * (B * projectiveMetricSq y V) ≤ ε * (B * projectiveMetricSq y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * projectiveMetricSq y V := by ring
            _ ≤ (ε₃ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEpsBLe hf
            _ ≤ ε₁ * projectiveMetricSq y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd hKappaProp1.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have htNonneg : 0 ≤ t y := nonneg_of_half_le_sigmoid hw (by linarith)
      have hg := abs_le.mp (hApproxOnCone y hy0).1
      have hyK : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine hEps2Self y hyK hy.1 χ ?_ ?_
      · have := neg_mul_log_two_le_sub_softplus hw (s := t y) (by linarith)
        rw [hChiEq]
        linarith [htv y]
      · intro V _
        rw [hLeviChi y hy0 V]
        have hf := hFormNonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have hLeviAdd : leviForm2 ψ₁ y V = leviForm2 ψ y V + leviForm2 g y V := levi_add (hSmoothAt hψ hy0) (hSmoothAt hInv hy0) V
        have hgl := (abs_le.mp ((hApproxOnCone y hy0).2 V)).2
        have h1 : (1 - lam) * (B * projectiveMetricSq y V) ≤ (ε₂ / 2) * projectiveMetricSq y V := by
          calc (1 - lam) * (B * projectiveMetricSq y V) ≤ ε * (B * projectiveMetricSq y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * projectiveMetricSq y V := by ring
            _ ≤ (ε₃ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEpsBLe hf
            _ ≤ (ε₂ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * projectiveMetricSq y V ≤ (ε₂ / 2) * projectiveMetricSq y V := mul_le_mul_of_nonneg_right hEta1LeEps hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := abs_lt_mul_log_inv_of_sigmoid_bounds hw hε hA hB'
    have hMinLe : m ≤ P y := hTauSpec y hy (by linarith)
    have hEpsLe2 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have hTripleBound : ∀ i, C.tripleForm δ χ y (polyMaps i y) ≤
        B * projectiveMetricSq y (polyMaps i y) - lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y (polyMaps i y)‖ ^ 2 := by
      intro i
      rw [hFormChi y hy0]
      have hf := hFormNonneg y hy.1 (polyMaps i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (polyMaps i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (polyMaps i y)).1).2
      have hAbsMulLe : b₁ * projectiveMetricSq y (polyMaps i y) ≤ |b₁| * projectiveMetricSq y (polyMaps i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * projectiveMetricSq y (polyMaps i y) ≤ |b₂| * projectiveMetricSq y (polyMaps i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * projectiveMetricSq y (polyMaps i y) := by positivity
      have hb2 : 0 ≤ |b₂| * projectiveMetricSq y (polyMaps i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans hAbsMulLe) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') hKappaProp1.le, mul_nonneg hKappaProp1.le hb1,
        mul_le_mul_of_nonneg_right hKappaProp2.le hb2]
    have hsum : ∑ i, C.tripleForm δ χ y (polyMaps i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.tripleForm δ χ y (polyMaps i y)
          ≤ ∑ i, (B * projectiveMetricSq y (polyMaps i y) -
              lam * (1 - lam) / w * ‖exists_conjugating (fun z => (t z : ℂ)) y (polyMaps i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hTripleBound i
        _ = B * ∑ i, projectiveMetricSq y (polyMaps i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have hMassSumLe : ∑ i, projectiveMetricSq y (polyMaps i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul hEpsLe2 hMinLe hm.le hk
            linarith [mul_le_mul_of_nonneg_left hMassSumLe hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((hLocalEstimates N n C δ hn).2.2.1 χ hChiSmooth y hy.1).2 (polyMaps i y) (hPolyMem y hy.1 i) hi
  have hFormCond : C.isAdmissibleWeight2 δ χ := by
    refine ⟨hChiSmooth, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := exists_smul_unit_period_point C.toCone (fun z hz c hc => ((hConeData.2.2 z hz).1 c hc).1) hy
    exact ((hLocalEstimates N n C δ hn).2.2.1 χ hChiSmooth y' hy'.1).1 c hc (hChiCond y' hy')
  refine ⟨χ, hFormCond, fun y hy => ⟨?_, ?_⟩⟩
  · rw [hChiEq]
    linarith [softplus_nonneg hw.le (t y)]
  · rw [hChiEq]
    have h1 := sub_softplus_nonpos hw (t y)
    have hg := abs_le.mp (hApproxOnCone y (hNeZero y hy)).1
    linarith [htv y]

end ArithmeticCore.Hyperbolic2
