/- Reading edition
For bounded-variation test functions, establishes continuity, integrability and Fourier
transform identities for exponentially twisted correlations, quadratic decay on vertical
lines, and recovers the correlation by vertical-line inversion.
-/

module

public import P.Zeta.L.LaplaceVerticalDecay
public import P.Zeta.C.CorrelationLaplaceIdentity
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology
open scoped FourierTransform

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace CorrelationInversion

theorem exists_abs_le_of_bounded_variation_on_icc {T : ℝ} {f : ℝ → ℝ} (hbv : BoundedVariationOn f (Set.Icc 0 T))
    (hz : ∀ u, u ∉ Set.Icc 0 T → f u = 0) : ∃ M : ℝ, ∀ u, |f u| ≤ M := by
  by_cases hT : (0 : ℝ) ≤ T
  · refine ⟨|f 0| + (eVariationOn f (Set.Icc 0 T)).toReal, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc 0 T
    · have h := hbv.dist_le hu (Set.left_mem_Icc.2 hT)
      rw [Real.dist_eq] at h
      have h' := abs_sub_abs_le_abs_sub (f u) (f 0)
      linarith
    · rw [hz u hu, abs_zero]
      exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  · refine ⟨0, fun u => ?_⟩
    have hu : u ∉ Set.Icc 0 T := fun h => hT (h.1.trans h.2)
    rw [hz u hu, abs_zero]

theorem countable_discontinuities_of_bv {T : ℝ} {f : ℝ → ℝ}
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → f u = 0) :
    {x | ¬ContinuousAt f x}.Countable := by
  obtain ⟨p, q, hp, hq, hf⟩ := hbv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  refine (((Set.countable_singleton (0 : ℝ)).union (Set.countable_singleton T)).union
    (hp.countable_not_continuousWithinAt.union hq.countable_not_continuousWithinAt)).mono ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_contra hNonzero
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, not_or, not_and,
    not_not] at hNonzero
  obtain ⟨⟨h0, hInnerBound⟩, hpx, hPowerCondition⟩ := hNonzero
  apply hx
  by_cases hmem : x ∈ Set.Icc 0 T
  · have hI : x ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 hInnerBound⟩
    have hw : ContinuousWithinAt f (Set.Icc 0 T) x := by
      rw [hf]
      exact (hpx hmem).sub (hPowerCondition hmem)
    exact hw.continuousAt (Icc_mem_nhds hI.1 hI.2)
  · have hn : (Set.Icc 0 T)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hmem
    have he : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem hn (fun u hu => (hz u hu).symm)
    exact continuousAt_const.congr he

theorem neg_prefix_exp_product_eq_zero_of_lt_abs {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) {y : ℝ}
    (hy : T < |y|) : shiftedCorrelation T F σ y = 0 := by
  unfold shiftedCorrelation
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro u hu
  rw [Set.uIcc_of_le hT.le] at hu
  have hn : u - y ∉ Set.Icc 0 T := by
    rintro ⟨h1, h2⟩
    rcases lt_abs.1 hy with h | h <;> linarith [hu.1, hu.2]
  simp only [(hF τ).2.2 _ hn, zero_mul]

theorem continuous_correlation {T : ℝ} {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) :
    Continuous (shiftedCorrelation T F σ) := by
  have hb : ∀ τ, ∃ M : ℝ, ∀ u, |F τ u| ≤ M := fun τ => exists_abs_le_of_bounded_variation_on_icc (hF τ).2.1 (hF τ).2.2
  choose M hM using hb
  show Continuous fun y => ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u
  refine continuous_finset_sum _ fun τ _ => continuous_iff_continuousAt.2 fun point => ?_
  have hD := countable_discontinuities_of_bv (hF τ).2.1 (hF τ).2.2
  have hTranslatedDiscontNull : volume ((fun x => x + point) '' {x | ¬ContinuousAt (F τ) x}) = 0 :=
    (hD.image _).measure_zero _
  have hae : ∀ᵐ u ∂volume, ContinuousAt (F τ) (u - point) := by
    rw [ae_iff]
    refine measure_mono_null ?_ hTranslatedDiscontNull
    intro u hu
    exact ⟨u - point, hu, by ring⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => M τ * M (σ * τ)) ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun y =>
      (((hF τ).1.comp (measurable_id.sub_const y)).mul (hF (σ * τ)).1).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ae_of_all _ fun u _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM τ _) (hM _ u) (abs_nonneg _) ((abs_nonneg _).trans (hM τ 0))
  · filter_upwards [hae] with u hu _
    exact (hu.comp_of_eq (continuousAt_const.sub continuousAt_id) rfl).mul continuousAt_const

theorem continuous_correlation_mul_exp {T : ℝ} {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c : ℝ) :
    Continuous fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x) :=
  (continuous_ofReal.comp (continuous_correlation hF σ)).mul (by fun_prop)

theorem integrable_correlation_mul_exp {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c : ℝ) :
    Integrable fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x) := by
  refine (continuous_correlation_mul_exp hF σ c).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun x hx => ?_
  have hlt : T < |x| := by
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  simp [neg_prefix_exp_product_eq_zero_of_lt_abs hT hF σ hlt]

theorem fourier_correlation_mul_exp {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c w : ℝ) :
    𝓕 (fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x)) w =
      twistedCorrelationTransform T F σ (c + ((-2 * Real.pi * w : ℝ) : ℂ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_correlation_exp_eq_transform hT hF σ]
  congr 1
  ext v
  rw [smul_eq_mul, show ((c : ℂ) + ((-2 * Real.pi * w : ℝ) : ℂ) * I) * v =
    c * v + ((-2 * Real.pi * v * w : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add]
  ring

theorem transform_quadratic_decay {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F)
    (σ : G) (c : ℝ) :
    ∃ K : ℝ, ∀ t : ℝ, ‖twistedCorrelationTransform T F σ (c + t * I)‖ ≤ K / (1 + |t|) ^ 2 := by
  have hd : ∀ τ, ∃ C : ℝ, ∀ a t : ℝ, -|c| ≤ a → a ≤ |c| →
      ‖truncatedLaplace T (F τ) (a + t * I)‖ ≤ C / (1 + |t|) :=
    fun τ => laplace_decay_on_strip hT (hF τ).1 (hF τ).2.1 (-|c|) |c|
  choose C hC using hd
  refine ⟨∑ τ : G, C (σ * τ) * C τ, fun t => ?_⟩
  unfold twistedCorrelationTransform
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [norm_mul]
  have h1 := hC (σ * τ) c t (neg_abs_le c) (le_abs_self c)
  have h2 : ‖truncatedLaplace T (F τ) (-(c + t * I))‖ ≤ C τ / (1 + |t|) := by
    have h := hC τ (-c) (-t) (neg_le_neg (le_abs_self c)) (neg_le_abs c)
    rw [abs_neg] at h
    have he : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [he]
    exact h
  calc _ ≤ C (σ * τ) / (1 + |t|) * (C τ / (1 + |t|)) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = _ := by rw [div_mul_div_comm, sq]

theorem integrable_fourier_correlation {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G)
    (c : ℝ) : Integrable (𝓕 fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x)) := by
  obtain ⟨K, hK⟩ := transform_quadratic_decay hT hF σ c
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have hcont : Continuous (𝓕 fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using (continuous_inner : Continuous fun p : ℝ × ℝ =>
        inner ℝ p.1 p.2)) (integrable_correlation_mul_exp hT hF σ c)
  have hbound : ∀ w : ℝ, ‖(𝓕 fun x : ℝ => (shiftedCorrelation T F σ x : ℂ) * cexp (c * x)) w‖ ≤
      K * (1 + ‖w‖) ^ (-(2 : ℝ)) := by
    intro w
    rw [fourier_correlation_mul_exp hT hF σ c w]
    refine (hK _).trans ?_
    have hw : |w| ≤ |-2 * Real.pi * w| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      nlinarith [Real.pi_gt_three, abs_nonneg w]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left hK0 (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith) 2)
  exact ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul K).mono'
    hcont.aestronglyMeasurable (ae_of_all _ hbound)

end CorrelationInversion

open CorrelationInversion in
theorem correlation_inversion_formula {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G)
    (c y : ℝ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
      shiftedCorrelation T F σ y := by
  have hinv := (integrable_correlation_mul_exp hT hF σ c).fourierInv_fourier_eq (integrable_fourier_correlation hT hF σ c)
    (continuous_correlation_mul_exp hF σ c).continuousAt (v := y)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [fourier_correlation_mul_exp hT hF σ c, smul_eq_mul] at hinv
  have hIntegralMulLeft := Measure.integral_comp_mul_left
    (fun t : ℝ => cexp (((t * -y : ℝ) : ℂ) * I) * twistedCorrelationTransform T F σ (c + (t : ℂ) * I))
    (-2 * Real.pi)
  have ha : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rw [ha, Complex.real_smul] at hIntegralMulLeft
  have key : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ t : ℝ, cexp (((t * -y : ℝ) : ℂ) * I) * twistedCorrelationTransform T F σ (c + (t : ℂ) * I) =
        (shiftedCorrelation T F σ y : ℂ) * cexp (c * y) := hIntegralMulLeft.symm.trans hinv
  have hg : ∀ t : ℝ, twistedCorrelationTransform T F σ (c + t * I) * cexp (-((c + t * I) * y)) =
      cexp (-(c * y)) * (cexp (((t * -y : ℝ) : ℂ) * I) * twistedCorrelationTransform T F σ (c + (t : ℂ) * I)) := by
    intro t
    rw [show -(((c : ℂ) + t * I) * y) = -(c * y) + ((t * -y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [hg]
  rw [integral_const_mul]
  calc _ = cexp (-(c * y)) * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, cexp (((t * -y : ℝ) : ℂ) * I) * twistedCorrelationTransform T F σ (c + (t : ℂ) * I)) := by
          push_cast
          ring
    _ = cexp (-(c * y)) * ((shiftedCorrelation T F σ y : ℂ) * cexp (c * y)) := by rw [key]
    _ = shiftedCorrelation T F σ y := by
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end ZetaTheory.ExplicitFormula
