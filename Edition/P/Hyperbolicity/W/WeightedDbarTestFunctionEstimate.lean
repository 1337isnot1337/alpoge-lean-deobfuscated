/- Reading edition
Combines weighted bounds, Levi form domination and cutoff hypotheses to control the
squared pairing of conjugate derivatives with test functions by a weighted integral.
-/

import P.Hyperbolicity.W.WirtingerTestFunctionIntegration
import P.Hyperbolicity.W.WeightedLeviEstimateByCutoffExhaustion

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace ArithmeticCore.Hyperbolic2.WeightedDbarDualEstimate

open WirtingerTestFunctionIntegration CutoffWeightedLeviEstimate

variable {n : ℕ}

private lemma continuous_of_zero_off_compact {E : Type*} [NormedAddCommGroup E] {Ω K : Set (ComplexVec n)}
    {f : ComplexVec n → E} (hOpen28 : IsOpen Ω) (hK : IsCompact K) (hSubset51 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (hOpen28.mem_nhds hy)
  · have hyNotK : y ∉ K := fun h => hy (hSubset51 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyNotK] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma memLp_of_zero_off_compact {E : Type*} [NormedAddCommGroup E] {Ω K : Set (ComplexVec n)}
    {f : ComplexVec n → E} (p : ENNReal) (hOpen28 : IsOpen Ω) (hK : IsCompact K) (hSubset51 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (continuous_of_zero_off_compact hOpen28 hK hSubset51 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma continuousOn_dbar {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : ComplexVec n) : ContinuousOn (fun y => wirtingerDbar g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen hOpen28 (by simp)
  unfold wirtingerDbar
  fun_prop

private lemma continuous_on_del {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : ComplexVec n) : ContinuousOn (fun y => exists_conjugating g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen hOpen28 (by simp)
  unfold exists_conjugating
  fun_prop


private lemma dbar_eq_zero_of_notMem_tsupport {θ : ComplexVec n → ℂ} (y : ComplexVec n) (hy : y ∉ tsupport θ) (v : ComplexVec n) :
    wirtingerDbar θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [wirtingerDbar, this]

private lemma del_eq_zero_of_notMem_tsupport {θ : ComplexVec n → ℂ} (y : ComplexVec n) (hy : y ∉ tsupport θ) (v : ComplexVec n) :
    exists_conjugating θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [exists_conjugating, this]

private lemma norm_exp_half_mul_sq (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma exp_half_mul_exp_neg_half (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma exp_neg_half_mul_exp_half (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, exp_half_mul_exp_neg_half]

private lemma memLp_two_of_lintegral_sq_lt_top2 {μ : Measure (ComplexVec n)} {f : ComplexVec n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma lintegral_sq_lt_top_of_Lp_two {μ : Measure (ComplexVec n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : ComplexVec n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma dbar_add (g : ComplexVec n → ℂ) (y u v : ComplexVec n) : wirtingerDbar g y (u + v) = wirtingerDbar g y u + wirtingerDbar g y v := by
  simp only [wirtingerDbar, smul_add, map_add]
  ring

private lemma dbar_smul (g : ComplexVec n → ℂ) (y : ComplexVec n) (c : ℂ) (v : ComplexVec n) :
    wirtingerDbar g y (c • v) = conj c * wirtingerDbar g y v := by
  have key : ∀ w : ComplexVec n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [wirtingerDbar]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma dbar_zero2 (g : ComplexVec n → ℂ) (y : ComplexVec n) : wirtingerDbar g y 0 = 0 := by
  simp [wirtingerDbar]

private lemma dbar_eq_sum_conj (g : ComplexVec n → ℂ) (y v : ComplexVec n) :
    wirtingerDbar g y v = ∑ i, conj (v i) * wirtingerDbar g y (restrictToVar i) := by
  have hDecomp : v = ∑ i, v i • restrictToVar i := by
    ext j
    simp [restrictToVar, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), wirtingerDbar g y (∑ i ∈ s, v i • restrictToVar i) = ∑ i ∈ s, conj (v i) * wirtingerDbar g y (restrictToVar i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dbar_zero2]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dbar_add, dbar_smul, ih]
  conv_lhs => rw [hDecomp]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem weighted_dbar_test_pairing_bound (hW : weakHormanderBasicEstimate) {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω)
    {g : ComplexVec n → ℂ} {F φ₀ φ ψ : ComplexVec n → ℝ} (hD : Dominated Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hHessian : ∀ y ∈ Ω, ∀ v, leviForm2 φ₀ y v + 2 * normSq2 (fun j => exists_conjugating (fun z => (ψ z : ℂ)) y (restrictToVar j)) * normSq2 v ≤
      leviForm2 φ y v)
    (η : ℕ → ComplexVec n → ℝ) (b : ℝ) (hη : ∀ k, isTestFunctionOn Ω fun z => (η k z : ℂ))
    (hEtaBound9 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (hCutoff2 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : mass2 Ω (fun y => normSq2 fun j => wirtingerDbar g y (restrictToVar j)) (φ - ψ) < ⊤)
    (hM : mass2 Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → ComplexVec n → ℂ) (hθ : ∀ j, isTestFunctionOn Ω (θ j)) :
    ‖∑ j, ∫ y, wirtingerDbar g y (restrictToVar j) * θ j y‖ ^ 2 ≤ 2 * (mass2 Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, wirtingerDbar (θ j) y (restrictToVar j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have hOmegaMeas : MeasurableSet Ω := hOpen28.measurableSet
  obtain ⟨hgs, hOmegaAux2, hFc, hBound⟩ := hD
  set w₂ : ComplexVec n → ℝ := fun y => φ y - ψ y with hWeightEq15
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (ComplexVec n) := ⋃ j, tsupport (θ j) with hKDef
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have hSubset51 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set alpha : ComplexVec n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * wirtingerDbar g y (restrictToVar i) with hTestFieldDef
  have hDegreeCont : ContinuousOn alpha Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (continuousOn_dbar hOpen28 hgs _)
  have hfv : MemLp alpha 2 (volume.restrict Ω) := by
    refine memLp_two_of_lintegral_sq_lt_top2 (hDegreeCont.aestronglyMeasurable hOmegaMeas) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun hOmegaMeas fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold normSq2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hTestFieldDef, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [norm_exp_half_mul_sq, mul_comm]
  set IsAutomorphicOfWeight : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp alpha with hProjDef
  set beta : ComplexVec n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with hVecDef
  have hav : MemLp beta 2 (volume.restrict Ω) := by
    refine (memLp_of_zero_off_compact 2 hOpen28 hK hSubset51 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [hVecDef, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp beta with hADef
  set family : {ϑ : ComplexVec n → ℂ // isTestFunctionOn Ω ϑ} × Fin n × Fin n → ComplexVec n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (wirtingerDbar p.1.1 y (restrictToVar p.2.1)) else 0) -
        (if i = p.2.1 then conj (wirtingerDbar p.1.1 y (restrictToVar p.2.2)) else 0)) with hFieldDef
  have hMemLp : ∀ p, MemLp (family p) 2 (volume.restrict Ω) := by
    intro p
    refine (memLp_of_zero_off_compact 2 hOpen28 p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (continuousOn_dbar isOpen_univ p.1.2.1.contDiffOn (restrictToVar p.2.1)).mono (subset_univ Ω)
      have h2 := (continuousOn_dbar isOpen_univ p.1.2.1.contDiffOn (restrictToVar p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [hFieldDef, vec, dbar_eq_zero_of_notMem_tsupport y hy]
  set D : {ϑ : ComplexVec n → ℂ // isTestFunctionOn Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (hMemLp p).toLp (family p) with hDDef
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with hZDef
  have hOrthMem : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hInnerIntegral2 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (wirtingerDbar p.1.1 y (restrictToVar p.2.1) * (X : ComplexVec n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        wirtingerDbar p.1.1 y (restrictToVar p.2.2) * (X : ComplexVec n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hMemLp p).coeFn_toLp] with y hy
    simp only [hDDef]
    rw [hy, PiLp.inner_apply]
    simp only [hFieldDef, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : ComplexVec n → ℂ // isTestFunctionOn Ω ϑ} → ComplexVec n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (exists_conjugating ϑ.1 y (restrictToVar i)) with hWeightedFieldDef
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (memLp_of_zero_off_compact 2 hOpen28 ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuous_on_del isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [hWeightedFieldDef, vec, del_eq_zero_of_notMem_tsupport y hy]
  set B : {ϑ : ComplexVec n → ℂ // isTestFunctionOn Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with hBDef
  have hAuxMemZ : IsAutomorphicOfWeight ∈ Z := by
    refine hOrthMem IsAutomorphicOfWeight fun p => ?_
    rw [hInnerIntegral2]
    have hMem120 := p.1.2
    calc _ = ∫ y in Ω, (wirtingerDbar g y (restrictToVar p.2.2) * wirtingerDbar p.1.1 y (restrictToVar p.2.1) -
          wirtingerDbar g y (restrictToVar p.2.1) * wirtingerDbar p.1.1 y (restrictToVar p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [hProjDef]
          rw [hy]
          simp only [hTestFieldDef, vec, PiLp.toLp_apply]
          linear_combination (wirtingerDbar p.1.1 y (restrictToVar p.2.1) * wirtingerDbar g y (restrictToVar p.2.2) -
            wirtingerDbar p.1.1 y (restrictToVar p.2.2) * wirtingerDbar g y (restrictToVar p.2.1)) * exp_half_mul_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_dbar_antisymm_eq_zero hOpen28 hgs hMem120 _ _
          · intro y hy
            rw [dbar_eq_zero_of_notMem_tsupport y (fun h => hy (hMem120.2.2 h)), dbar_eq_zero_of_notMem_tsupport y (fun h => hy (hMem120.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : ComplexVec n → ℂ // isTestFunctionOn Ω ϑ}) y v,
      conj (exists_conjugating ϑ.1 y v) = wirtingerDbar (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := wirtinger_dz_conj (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((test_function_conj ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have hBMem : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine hOrthMem (B ϑ) fun p => ?_
    rw [hInnerIntegral2]
    calc _ = ∫ y in Ω, (wirtingerDbar (fun z => conj (ϑ.1 z)) y (restrictToVar p.2.2) * wirtingerDbar p.1.1 y (restrictToVar p.2.1) -
          wirtingerDbar (fun z => conj (ϑ.1 z)) y (restrictToVar p.2.1) * wirtingerDbar p.1.1 y (restrictToVar p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [hBDef]
          rw [hy]
          simp only [hWeightedFieldDef, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (wirtingerDbar p.1.1 y (restrictToVar p.2.1) * conj (exists_conjugating ϑ.1 y (restrictToVar p.2.2)) -
            wirtingerDbar p.1.1 y (restrictToVar p.2.2) * conj (exists_conjugating ϑ.1 y (restrictToVar p.2.1))) * exp_half_mul_exp_neg_half (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_dbar_antisymm_eq_zero hOpen28 (test_function_conj ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [dbar_eq_zero_of_notMem_tsupport y (fun h => hy (p.1.2.2.2 h)), dbar_eq_zero_of_notMem_tsupport y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with hAPrimeDef2
  have hProjMemZ : A' ∈ Z := Z.starProjection_apply_mem A
  have hOrth : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪IsAutomorphicOfWeight, A⟫_ℂ = ⟪IsAutomorphicOfWeight, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal hAuxMemZ hOrth
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (hBMem ϑ) hOrth
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : ComplexVec n → ComplexVec n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y i with hAlphaPrimeDef
  set t : ComplexVec n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (wirtingerDbar (θ j) y (restrictToVar j))
    with htDef2
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable hOmegaMeas
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have hFinite : mass2 Ω (fun y => normSq2 (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun hOmegaMeas fun y _ => ?_) (lintegral_sq_lt_top_of_Lp_two A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold normSq2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hAlphaPrimeDef, Pi.sub_apply]
    rw [norm_exp_half_mul_sq, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [hWeightEq15]
  have hCont : ∀ j, ContinuousOn (fun y => wirtingerDbar (θ j) y (restrictToVar j)) Ω := fun j =>
    (continuousOn_dbar isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hOmegaMeas
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (hCont j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, wirtingerDbar (θ j) y (restrictToVar j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with hRDef
  have hIntegrable : IntegrableOn (fun y => ‖∑ j, wirtingerDbar (θ j) y (restrictToVar j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (memLp_of_zero_off_compact 1 hOpen28 hK hSubset51 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => hCont j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, wirtingerDbar (θ j) y (restrictToVar j) = 0 := fun j =>
        dbar_eq_zero_of_notMem_tsupport y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have hIntegral : mass2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [hRDef, ofReal_integral_eq_lintegral_ofReal hIntegrable (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun hOmegaMeas fun y _ => ?_
    congr 1
    simp only [htDef2]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, wirtingerDbar (θ j) y (restrictToVar j)‖ ^ 2) * e
  have hT : ∀ ϑ, isTestFunctionOn Ω ϑ → ∫ y in Ω, (∑ j, α' y j * exists_conjugating ϑ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ hMem120
    have ha : ∫ y in Ω, (∑ j, α' y j * exists_conjugating ϑ y (restrictToVar j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, hMem120⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, hMem120⟩).coeFn_toLp] with y hy
      simp only [hBDef]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hWeightedFieldDef, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, hAlphaPrimeDef]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [hWeightEq15]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y i * exists_conjugating ϑ y (restrictToVar i)) * e
    have hc' : ⟪B ⟨ϑ, hMem120⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * exists_conjugating ϑ y (restrictToVar i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, hMem120⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [hBDef, hADef]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hWeightedFieldDef, hVecDef, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * exists_conjugating ϑ y (restrictToVar i)) * exp_neg_half_mul_exp_half (w₂ y)
    have hIntegrable2 : ∀ i, Integrable (fun y => conj (θ i y) * exists_conjugating ϑ y (restrictToVar i)) := fun i => by
      refine memLp_one_iff_integrable.1 (memLp_of_zero_off_compact 1 hOpen28 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (continuous_on_del isOpen_univ hMem120.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hIntegrableConj : ∀ i, Integrable (fun y => conj (wirtingerDbar (θ i) y (restrictToVar i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (memLp_of_zero_off_compact 1 hOpen28 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (continuousOn_dbar isOpen_univ (hθ i).1.contDiffOn _))).mul
          hMem120.1.continuous).continuousOn
      · intro y hy
        simp [dbar_eq_zero_of_notMem_tsupport y hy]
    have hIntegrationByParts : ∀ i, ∫ y, conj (θ i y) * exists_conjugating ϑ y (restrictToVar i) = -∫ y, conj (wirtingerDbar (θ i) y (restrictToVar i)) * ϑ y :=
      fun i => by
        rw [integral_mul_dz_eq_neg hOpen28 ((test_function_conj (hθ i)).1.of_le (by simp)).contDiffOn hMem120 (restrictToVar i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [wirtinger_dz_conj ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, hMem120⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, hMem120⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * exists_conjugating ϑ y (restrictToVar i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * exists_conjugating ϑ y (restrictToVar i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (wirtingerDbar (θ i) y (restrictToVar i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => hIntegrable2 i]
          simp only [hIntegrationByParts, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (wirtingerDbar (θ i) y (restrictToVar i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => hIntegrableConj i).symm
      _ = ∫ y in Ω, ∑ i, conj (wirtingerDbar (θ i) y (restrictToVar i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hMem120.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun hOmegaMeas fun y _ => ?_
          simp only [htDef2]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (wirtingerDbar (θ i) y (restrictToVar i))) * ϑ y)) * e
  have hS : ∀ ϑ, isTestFunctionOn Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * wirtingerDbar ϑ y (restrictToVar j) - α' y j * wirtingerDbar ϑ y (restrictToVar k)) = 0 := by
    intro ϑ hMem120 j k
    have h0 : ⟪D (⟨ϑ, hMem120⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, hMem120⟩, j, k), rfl⟩) hProjMemZ
    rw [hInnerIntegral2] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [hAlphaPrimeDef]
    ring
  have hL := weighted_levi_integral_le_two_mul_mass hW hOpen28 hOmegaAux2 (fun y hy v => (hBound y hy).2 v |>.1) hφ hψ hHessian η b hη hEtaBound9 hCutoff2 α' t
    hα ht hFinite (hIntegral ▸ ENNReal.ofReal_lt_top) hT hS
  have hIntegrableCoord : ∀ i, Integrable (fun y => wirtingerDbar g y (restrictToVar i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (memLp_of_zero_off_compact 1 hOpen28 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (continuousOn_dbar hOpen28 hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hSumEqInner : ‖∑ j, ∫ y, wirtingerDbar g y (restrictToVar j) * θ j y‖ = ‖⟪IsAutomorphicOfWeight, A⟫_ℂ‖ := by
    have h : ⟪IsAutomorphicOfWeight, A⟫_ℂ = -conj (∑ j, ∫ y, wirtingerDbar g y (restrictToVar j) * θ j y) := by
      calc ⟪IsAutomorphicOfWeight, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, wirtingerDbar g y (restrictToVar j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [hProjDef, hADef]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hTestFieldDef, hVecDef, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (wirtingerDbar g y (restrictToVar i)) * conj (θ i y))) *
              exp_neg_half_mul_exp_half (w₂ y)
        _ = ∫ y, -conj (∑ j, wirtingerDbar g y (restrictToVar j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => hIntegrableCoord i]
    rw [h, norm_neg, Complex.norm_conj]
  have hInnerSqLeMass : ‖⟪IsAutomorphicOfWeight, A'⟫_ℂ‖ₑ ^ 2 ≤ mass2 Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : ComplexVec n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with hA6
    set c : ComplexVec n → ℝ := fun y => leviForm2 φ₀ y (α' y) * Real.exp (-φ y) with hcEq
    have hPointwiseInner : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(IsAutomorphicOfWeight : ComplexVec n → EuclideanSpace ℂ (Fin n)) y,
        (A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem hOmegaMeas] with y hy hMem121
      simp only [hProjDef]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hAComponent : ∀ i, (A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [hAlphaPrimeDef]
        rw [← mul_assoc, exp_neg_half_mul_exp_half, one_mul]
      have hinner : ⟪alpha y, (A' : ComplexVec n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (wirtingerDbar g y (α' y)) := by
        rw [PiLp.inner_apply, dbar_eq_sum_conj, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hTestFieldDef, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, hAComponent]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (wirtingerDbar g y (restrictToVar i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, hPointwiseBounds2⟩ := hBound y hMem121
      obtain ⟨hDbarFirst, hdb⟩ := hPointwiseBounds2 (α' y)
      have h1 : ‖wirtingerDbar g y (α' y)‖ ≤ Real.sqrt (F y * leviForm2 φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [hWeightEq15]
        ring
      have hac : a y * c y = (F y * leviForm2 φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [hA6, hcEq]
        linear_combination (F y * leviForm2 φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 hDbarFirst), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hContinuousTest : ∀ u : ComplexVec n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable hOmegaMeas
    have hSqrtAMeas : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable hOmegaMeas).mul (hContinuousTest _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (hOmegaAux2.fderiv_of_isOpen hOpen28 (m := 1) (by simp)).continuousOn_fderiv_of_isOpen hOpen28 le_rfl
    have hlm : AEStronglyMeasurable (fun y => leviForm2 φ₀ y (α' y)) (volume.restrict Ω) := by
      have hProdMeas := (hL2.aestronglyMeasurable hOmegaMeas).prodMk hα
      have hcont : Continuous (fun p : (ComplexVec n →L[ℝ] ComplexVec n →L[ℝ] ℝ) × ComplexVec n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable hProdMeas).congr (ae_of_all _ fun y => ?_)
      simp only [leviForm2]
    have hSqrtCMeas : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (hContinuousTest _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two hSqrtAMeas hSqrtCMeas
    simp only [Pi.mul_apply, hsq] at hH
    have hInnerLeSqrtMass : ‖⟪IsAutomorphicOfWeight, A'⟫_ℂ‖ₑ ≤ (mass2 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hPointwiseInner).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [hA6, nsmul_eq_mul]
    calc ‖⟪IsAutomorphicOfWeight, A'⟫_ℂ‖ₑ ^ 2 ≤ ((mass2 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' hInnerLeSqrtMass 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hRNonneg : 0 ≤ R := setIntegral_nonneg hOmegaMeas fun y _ => by positivity
  have hInnerSqOfReal : ENNReal.ofReal (‖⟪IsAutomorphicOfWeight, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (mass2 Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine hInnerSqLeMass.trans ?_
    calc mass2 Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (leviForm2 φ₀ y (α' y) * Real.exp (-φ y))
        ≤ mass2 Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← hIntegral]
          gcongr
      _ = ENNReal.ofReal (2 * (mass2 Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [hSumEqInner, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hInnerSqOfReal

end ArithmeticCore.Hyperbolic2.WeightedDbarDualEstimate
